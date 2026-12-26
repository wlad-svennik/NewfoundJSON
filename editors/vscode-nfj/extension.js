"use strict";

const { execFile } = require("child_process");
const fs = require("fs");
const path = require("path");
const vscode = require("vscode");
const {
  inferCursorTabColumn,
  preparePasteEdit,
  parseDiagnostic,
} = require("./lib/nfjt");
const {
  TOKEN_TYPES,
  TOKEN_MODIFIERS,
  analyzeNfjStrata,
} = require("./lib/nfj_stratum");

function workspaceRootFor(doc) {
  const folder = doc ? vscode.workspace.getWorkspaceFolder(doc.uri) : undefined;
  if (folder) {
    return folder.uri.fsPath;
  }
  const first = vscode.workspace.workspaceFolders && vscode.workspace.workspaceFolders[0];
  return first ? first.uri.fsPath : undefined;
}

function resolveBinary(settingKey, workspaceRelPaths, fallbackCommand, doc) {
  const configured = (vscode.workspace.getConfiguration("nfj").get(settingKey) || "").trim();
  if (configured) {
    return configured;
  }
  const root = workspaceRootFor(doc);
  if (root) {
    for (const rel of workspaceRelPaths) {
      const candidate = path.join(root, rel);
      if (fs.existsSync(candidate)) {
        return candidate;
      }
    }
  }
  return fallbackCommand;
}

function resolveNfjBinary(doc) {
  return resolveBinary("executablePath", ["native/nfj", "native/nfj.exe"], "nfj", doc);
}

function resolveDepthBinary(doc) {
  return resolveBinary(
    "depthExecutablePath",
    [
      "research/duplication-depth/native-transfer/.build/nfj-depth",
      "research/duplication-depth/native-transfer/.build/nfj-depth.exe",
    ],
    "nfj-depth",
    doc
  );
}

function runCli(cmd, args, stdinText, cwd) {
  return new Promise((resolve) => {
    const child = execFile(
      cmd,
      args,
      { cwd, timeout: 15000, maxBuffer: 16 * 1024 * 1024 },
      (error, stdout, stderr) => {
        resolve({
          code: error ? (typeof error.code === "number" ? error.code : 1) : 0,
          missing: Boolean(error && error.code === "ENOENT"),
          stdout: stdout || "",
          stderr: stderr || (error ? error.message : ""),
        });
      }
    );
    if (child.stdin) {
      child.stdin.end(stdinText, "utf8");
    }
  });
}

async function formatNfjDocumentText(doc) {
  const source = doc.getText();
  const cwd = workspaceRootFor(doc);
  let res = await runCli(resolveNfjBinary(doc), ["--fmt"], source, cwd);
  if (res.missing && cwd) {
    const pyScript = path.join(cwd, "NewfoundJSON.py");
    if (fs.existsSync(pyScript)) {
      res = await runCli("python3", [pyScript, "--fmt"], source, cwd);
    }
  }
  return res;
}

// Editor suggestions apply only until the CLI has accepted that exact text.
const checkedVersions = new WeakMap();

async function checkDocument(doc, diagnostics, stratumDiagnostics, notifySuccess) {
  if (!doc || (doc.languageId !== "nfj" && doc.languageId !== "nfjt")) {
    return;
  }
  const isTabs = doc.languageId === "nfjt" || doc.fileName.endsWith(".nfjt");
  const args = isTabs ? ["--tabs", "--check-only"] : ["--check-only"];
  const version = doc.version;
  const source = doc.getText();
  const cwd = workspaceRootFor(doc);
  let res = await runCli(resolveNfjBinary(doc), args, source, cwd);

  // Fall back to standalone NewfoundJSON.py for ordinary `.nfj` files if `nfj` is not built yet.
  if (res.missing && !isTabs && cwd) {
    const pyScript = path.join(cwd, "NewfoundJSON.py");
    if (fs.existsSync(pyScript)) {
      res = await runCli("python3", [pyScript, "--check-only"], source, cwd);
    }
  }

  if (doc.isClosed || doc.version !== version) return;
  if (res.missing) {
    if (notifySuccess) {
      vscode.window.showWarningMessage(
        "NewfoundJSON: could not find `nfj` executable. Run `./native/build.sh` or set `nfj.executablePath`."
      );
    }
    return;
  }

  if (res.code === 0) {
    checkedVersions.set(doc, version);
    stratumDiagnostics.delete(doc.uri);
    diagnostics.delete(doc.uri);
    if (notifySuccess) {
      vscode.window.showInformationMessage("NewfoundJSON: OK");
    }
    return;
  }

  const parsed = parseDiagnostic(source, res.stderr);
  const line = Math.min(parsed.line, Math.max(0, doc.lineCount - 1));
  const lineText = doc.lineAt(line).text;
  const startChar = Math.min(parsed.character, lineText.length);
  const range = new vscode.Range(line, startChar, line, lineText.length);
  const diag = new vscode.Diagnostic(range, parsed.message, vscode.DiagnosticSeverity.Error);
  diag.source = "NewfoundJSON";
  diagnostics.set(doc.uri, [diag]);
  if (notifySuccess) {
    vscode.window.showErrorMessage(`NewfoundJSON: ${parsed.message}`);
  }
}

async function openConvertedDocument(editor, flag, targetLanguage) {
  const doc = editor.document;
  const res = await runCli(resolveNfjBinary(doc), [flag], doc.getText(), workspaceRootFor(doc));
  if (res.missing) {
    vscode.window.showErrorMessage(
      "NewfoundJSON: `nfj` executable not found. Run `./native/build.sh` or configure `nfj.executablePath`."
    );
    return;
  }
  if (res.code !== 0) {
    vscode.window.showErrorMessage(`NewfoundJSON (${flag}): ${res.stderr.trim()}`);
    return;
  }
  const opened = await vscode.workspace.openTextDocument({
    language: targetLanguage,
    content: res.stdout,
  });
  await vscode.window.showTextDocument(opened, { preview: false });
}

async function inferDuplicationDepth(editor) {
  const doc = editor.document;
  const cwd = workspaceRootFor(doc);
  let source = doc.getText();
  const isTabs = doc.languageId === "nfjt" || doc.fileName.endsWith(".nfjt");
  if (isTabs) {
    const expanded = await runCli(resolveNfjBinary(doc), ["--to-nfj"], source, cwd);
    if (expanded.code !== 0) {
      vscode.window.showErrorMessage(`NewfoundJSON (--to-nfj): ${expanded.stderr.trim()}`);
      return;
    }
    source = expanded.stdout;
  }
  const res = await runCli(resolveDepthBinary(doc), ["--infer"], source, cwd);
  if (res.missing) {
    vscode.window.showErrorMessage(
      "NewfoundJSON: `nfj-depth` executable not found. Build it or configure `nfj.depthExecutablePath`."
    );
    return;
  }
  if (res.code !== 0) {
    vscode.window.showErrorMessage(`nfj-depth: ${res.stderr.trim() || "uncertified"}`);
    return;
  }
  vscode.window.showInformationMessage(`NewfoundJSON minimum duplication depth: ${res.stdout.trim()}`);
}

async function pasteAlignedTabs(editor) {
  const doc = editor.document;
  const clipboard = await vscode.env.clipboard.readText();
  if (!clipboard) {
    return;
  }
  const sel = editor.selection;
  const prefixRange = new vscode.Range(new vscode.Position(0, 0), sel.start);
  const prefixText = doc.getText(prefixRange);
  const { targetCol } = inferCursorTabColumn(prefixText);

  const res = await runCli(
    resolveNfjBinary(doc),
    ["--paste-tabs", String(targetCol)],
    clipboard,
    workspaceRootFor(doc)
  );
  if (res.missing) {
    vscode.window.showErrorMessage(
      "NewfoundJSON: `nfj` executable not found. Run `./native/build.sh` or configure `nfj.executablePath`."
    );
    return;
  }
  if (res.code !== 0) {
    vscode.window.showErrorMessage(`NewfoundJSON (--paste-tabs): ${res.stderr.trim()}`);
    return;
  }

  const plan = preparePasteEdit(prefixText, res.stdout);
  const replaceStart = new vscode.Position(
    sel.start.line,
    Math.max(0, sel.start.character - plan.replaceLinePrefixChars)
  );
  const replaceRange = new vscode.Range(replaceStart, sel.end);
  await editor.edit((builder) => {
    builder.replace(replaceRange, plan.text);
  });
}

function updateLiveNfjStrataAndDecorations(doc, stratumDiagnostics, parenDecoration) {
  if (!doc || doc.languageId !== "nfj") {
    return null;
  }
  const analysis = analyzeNfjStrata(doc.getText());
  const live = checkedVersions.get(doc) === doc.version ? [] : analysis.diagnostics;
  const diags = live.map((d) => {
    const line = Math.min(d.line, Math.max(0, doc.lineCount - 1));
    const lineLen = doc.lineAt(line).text.length;
    const startChar = Math.min(d.character, lineLen);
    const endChar = Math.min(startChar + Math.max(1, d.length), lineLen);
    const diag = new vscode.Diagnostic(
      new vscode.Range(line, startChar, line, endChar),
      d.message,
      vscode.DiagnosticSeverity.Error
    );
    diag.source = "NewfoundJSON (stratum)";
    return diag;
  });
  stratumDiagnostics.set(doc.uri, diags);

  const decorateEnabled = vscode.workspace.getConfiguration("nfj").get("decorateParenBlocks", true);
  for (const editor of vscode.window.visibleTextEditors) {
    if (editor.document.uri.toString() !== doc.uri.toString()) {
      continue;
    }
    if (!decorateEnabled) {
      editor.setDecorations(parenDecoration, []);
      continue;
    }
    const ranges = [];
    for (const block of analysis.multilineParenBlocks) {
      const startLine = Math.max(0, Math.min(block.startLine, doc.lineCount - 1));
      const endLine = Math.max(startLine, Math.min(block.endLine, doc.lineCount - 1));
      const targetCol = Math.max(0, 4 * Math.max(0, block.depth));
      for (let ln = startLine; ln <= endLine; ln += 1) {
        const text = doc.lineAt(ln).text;
        if (text.trim().length === 0) {
          continue;
        }
        const firstNonWs = text.search(/\S/);
        const anchor = firstNonWs >= 0 ? Math.min(firstNonWs, targetCol) : 0;
        ranges.push(new vscode.Range(ln, anchor, ln, text.length));
      }
    }
    editor.setDecorations(parenDecoration, ranges);
  }

  return analysis;
}

function activate(context) {
  const diagnostics = vscode.languages.createDiagnosticCollection("newfoundjson");
  const stratumDiagnostics = vscode.languages.createDiagnosticCollection("newfoundjson-strata");
  const parenBlockDecoration = vscode.window.createTextEditorDecorationType({
    isWholeLine: false,
    borderWidth: "0 0 0 2px",
    borderStyle: "solid",
    light: {
      borderColor: "rgba(47, 129, 247, 0.35)",
      backgroundColor: "rgba(47, 129, 247, 0.03)",
    },
    dark: {
      borderColor: "rgba(121, 192, 255, 0.32)",
      backgroundColor: "rgba(121, 192, 255, 0.035)",
    },
  });
  context.subscriptions.push(diagnostics, stratumDiagnostics, parenBlockDecoration);

  const semanticLegend = new vscode.SemanticTokensLegend(TOKEN_TYPES, TOKEN_MODIFIERS);
  const semanticProvider = {
    provideDocumentSemanticTokens(doc) {
      const analysis =
        updateLiveNfjStrataAndDecorations(doc, stratumDiagnostics, parenBlockDecoration) ||
        analyzeNfjStrata(doc.getText());
      const builder = new vscode.SemanticTokensBuilder(semanticLegend);
      for (const tok of analysis.semanticTokens) {
        builder.push(tok.line, tok.character, tok.length, tok.typeIndex, tok.modifiers);
      }
      return builder.build();
    },
  };

  const formattingProvider = {
    async provideDocumentFormattingEdits(doc) {
      const res = await formatNfjDocumentText(doc);
      if (res.missing || res.code !== 0) {
        return [];
      }
      const current = doc.getText();
      if (res.stdout === current) {
        return [];
      }
      const lastLine = Math.max(0, doc.lineCount - 1);
      const fullRange = new vscode.Range(0, 0, lastLine, doc.lineAt(lastLine).text.length);
      return [vscode.TextEdit.replace(fullRange, res.stdout)];
    },
  };

  for (const editor of vscode.window.visibleTextEditors) {
    if (editor.document.languageId === "nfj") {
      updateLiveNfjStrataAndDecorations(editor.document, stratumDiagnostics, parenBlockDecoration);
    }
  }

  context.subscriptions.push(
    vscode.languages.registerDocumentSemanticTokensProvider(
      { language: "nfj" },
      semanticProvider,
      semanticLegend
    ),
    vscode.languages.registerDocumentFormattingEditProvider({ language: "nfj" }, formattingProvider),
    vscode.window.onDidChangeActiveTextEditor((editor) => {
      if (editor && editor.document.languageId === "nfj") {
        updateLiveNfjStrataAndDecorations(editor.document, stratumDiagnostics, parenBlockDecoration);
      }
    }),
    vscode.workspace.onDidOpenTextDocument((doc) => {
      if (doc.languageId === "nfj") {
        updateLiveNfjStrataAndDecorations(doc, stratumDiagnostics, parenBlockDecoration);
      }
    }),
    vscode.workspace.onDidChangeTextDocument((event) => {
      if (event.contentChanges.length) diagnostics.delete(event.document.uri);
      if (event.document.languageId === "nfj") {
        updateLiveNfjStrataAndDecorations(event.document, stratumDiagnostics, parenBlockDecoration);
      }
    }),
    vscode.workspace.onDidSaveTextDocument((doc) => {
      if (vscode.workspace.getConfiguration("nfj").get("checkOnSave", true)) {
        checkDocument(doc, diagnostics, stratumDiagnostics, false);
      }
    }),
    vscode.workspace.onDidCloseTextDocument((doc) => {
      diagnostics.delete(doc.uri);
      stratumDiagnostics.delete(doc.uri);
    }),
    vscode.commands.registerCommand("nfj.checkDocument", () => {
      const editor = vscode.window.activeTextEditor;
      if (editor) {
        checkDocument(editor.document, diagnostics, stratumDiagnostics, true);
      }
    }),
    vscode.commands.registerCommand("nfj.formatDocument", async () => {
      const editor = vscode.window.activeTextEditor;
      if (!editor || editor.document.languageId !== "nfj") {
        return;
      }
      const res = await formatNfjDocumentText(editor.document);
      if (res.missing) {
        vscode.window.showWarningMessage(
          "NewfoundJSON: could not find `nfj` executable. Run `./native/build.sh` or set `nfj.executablePath`."
        );
        return;
      }
      if (res.code !== 0) {
        vscode.window.showErrorMessage(`NewfoundJSON (--fmt): ${res.stderr.trim()}`);
        return;
      }
      await vscode.commands.executeCommand("editor.action.formatDocument");
    }),
    vscode.commands.registerCommand("nfj.convertToTabs", () => {
      const editor = vscode.window.activeTextEditor;
      if (editor) {
        openConvertedDocument(editor, "--to-tabs", "nfjt");
      }
    }),
    vscode.commands.registerCommand("nfj.convertToNfj", () => {
      const editor = vscode.window.activeTextEditor;
      if (editor) {
        openConvertedDocument(editor, "--to-nfj", "nfj");
      }
    }),
    vscode.commands.registerCommand("nfj.inferDepth", () => {
      const editor = vscode.window.activeTextEditor;
      if (editor) {
        inferDuplicationDepth(editor);
      }
    }),
    vscode.commands.registerCommand("nfj.pasteAlignedTabs", () => {
      const editor = vscode.window.activeTextEditor;
      if (editor) {
        pasteAlignedTabs(editor);
      }
    })
  );
}

function deactivate() {}

module.exports = { activate, deactivate };
