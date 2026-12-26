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

async function checkDocument(doc, diagnostics, notifySuccess) {
  if (!doc || (doc.languageId !== "nfj" && doc.languageId !== "nfjt")) {
    return;
  }
  const isTabs = doc.languageId === "nfjt" || doc.fileName.endsWith(".nfjt");
  const args = isTabs ? ["--tabs", "--check-only"] : ["--check-only"];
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

  if (res.missing) {
    if (notifySuccess) {
      vscode.window.showWarningMessage(
        "NewfoundJSON: could not find `nfj` executable. Run `./native/build.sh` or set `nfj.executablePath`."
      );
    }
    return;
  }

  if (res.code === 0) {
    diagnostics.set(doc.uri, []);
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

function activate(context) {
  const diagnostics = vscode.languages.createDiagnosticCollection("newfoundjson");
  context.subscriptions.push(diagnostics);

  context.subscriptions.push(
    vscode.workspace.onDidSaveTextDocument((doc) => {
      if (vscode.workspace.getConfiguration("nfj").get("checkOnSave", true)) {
        checkDocument(doc, diagnostics, false);
      }
    }),
    vscode.workspace.onDidCloseTextDocument((doc) => {
      diagnostics.delete(doc.uri);
    }),
    vscode.commands.registerCommand("nfj.checkDocument", () => {
      const editor = vscode.window.activeTextEditor;
      if (editor) {
        checkDocument(editor.document, diagnostics, true);
      }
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
