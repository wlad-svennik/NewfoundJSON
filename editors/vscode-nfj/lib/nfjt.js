"use strict";

const CLOSING = { "(": ")", "[": "]", "{": "}", "<": ">" };
const CLOSERS = new Set([")", "]", "}", ">"]);

function countLeadingTabs(line) {
  let i = 0;
  while (i < line.length && line[i] === "\t") {
    i += 1;
  }
  return i;
}

/**
 * Scan the `.nfjt` document prefix up to the cursor using the exact bracket
 * shift rules of `Native.Layout.groups` (`{` +1, `<` -1, `(`/`[` 0).
 */
function inferCursorTabColumn(prefixText) {
  const norm = prefixText.replace(/\r\n/g, "\n").replace(/\r/g, "\n");
  const lines = norm.split("\n");
  const stack = [];

  for (let lineIdx = 0; lineIdx < lines.length; lineIdx += 1) {
    const row = lines[lineIdx];
    const lineTabs = countLeadingTabs(row);
    let i = lineTabs;
    while (i < row.length) {
      const ch = row[i];
      if (ch === "-" && row[i + 1] === "-") {
        break;
      }
      if (ch === "\"") {
        i += 1;
        while (i < row.length) {
          if (row[i] === "\\") {
            i += 2;
          } else if (row[i] === "\"") {
            i += 1;
            break;
          } else {
            i += 1;
          }
        }
        continue;
      }
      const col =
        stack.length > 0 && stack[stack.length - 1].startLine === lineIdx
          ? stack[stack.length - 1].inside
          : lineTabs;
      if (Object.prototype.hasOwnProperty.call(CLOSING, ch)) {
        const inside = ch === "{" ? col + 1 : ch === "<" ? col - 1 : col;
        stack.push({ close: CLOSING[ch], startLine: lineIdx, startCol: col, inside });
      } else if (CLOSERS.has(ch)) {
        if (stack.length > 0 && stack[stack.length - 1].close === ch) {
          stack.pop();
        }
      }
      i += 1;
    }
  }

  const curLineIdx = lines.length - 1;
  const curLine = lines[curLineIdx];
  const lineTabs = countLeadingTabs(curLine);
  const afterTabs = curLine.slice(lineTabs);
  const hasCodeBeforeCursor = afterTabs.trim().length > 0;
  const top = stack.length > 0 ? stack[stack.length - 1] : null;
  const inlineCol = top && top.startLine === curLineIdx ? top.inside : lineTabs;
  const targetCol = top ? Math.max(0, top.inside) : lineTabs;

  return {
    targetCol,
    lineTabs,
    inlineCol,
    hasCodeBeforeCursor,
    curLine,
  };
}

/**
 * Compute how an aligned `.nfjt` snippet returned by `nfj --paste-tabs COL`
 * should be spliced at the current cursor/selection so tabs never appear after
 * spaces or code.
 */
function preparePasteEdit(prefixText, alignedSnippet) {
  const info = inferCursorTabColumn(prefixText);
  const snippetLines = alignedSnippet.replace(/\r\n/g, "\n").replace(/\r/g, "\n").split("\n");
  if (snippetLines.length === 0) {
    return { replaceLinePrefixChars: 0, text: "" };
  }

  if (!info.hasCodeBeforeCursor) {
    const contextSpaces = info.curLine.slice(info.lineTabs);
    const firstAfterTabs = snippetLines[0].slice(countLeadingTabs(snippetLines[0]));
    const carrySpaces =
      contextSpaces.length > 0 && !firstAfterTabs.startsWith(" ") ? contextSpaces : "";
    const adjusted = snippetLines
      .map((line) => {
        if (line.trim().length === 0) {
          return "";
        }
        const t = countLeadingTabs(line);
        return "\t".repeat(t) + carrySpaces + line.slice(t);
      })
      .join("\n");
    return {
      replaceLinePrefixChars: info.curLine.length,
      text: adjusted,
    };
  }

  const firstTabs = countLeadingTabs(snippetLines[0]);
  if (firstTabs === info.inlineCol) {
    const head = snippetLines[0].slice(firstTabs);
    const rest = snippetLines.slice(1);
    return {
      replaceLinePrefixChars: 0,
      text: [head, ...rest].join("\n"),
    };
  }

  return {
    replaceLinePrefixChars: 0,
    text: "\n" + snippetLines.join("\n"),
  };
}

function offsetToLineCol(source, charOffset) {
  const clamped = Math.max(0, Math.min(charOffset, source.length));
  let line = 0;
  let lineStart = 0;
  for (let i = 0; i < clamped; i += 1) {
    if (source[i] === "\n") {
      line += 1;
      lineStart = i + 1;
    }
  }
  return { line, character: clamped - lineStart };
}

function byteOffsetToLineCol(source, byteOffset) {
  const buf = Buffer.from(source, "utf8");
  const clamped = Math.max(0, Math.min(byteOffset, buf.length));
  const prefix = buf.subarray(0, clamped).toString("utf8");
  return offsetToLineCol(source, prefix.length);
}

/**
 * Extract `{ line, character, message }` (0-based) from `nfj` or `NewfoundJSON.py` stderr.
 */
function parseDiagnostic(source, stderrText) {
  const message = (stderrText || "").trim().replace(/^NewfoundJSON:\s*/, "");
  const lineMatch = message.match(/\bline\s+(\d+):\s*(.*)/i);
  if (lineMatch) {
    const line = Math.max(0, parseInt(lineMatch[1], 10) - 1);
    return { line, character: 0, message };
  }
  const byteMatch = message.match(/\bat byte\s+(\d+)\b/i);
  if (byteMatch) {
    const pos = byteOffsetToLineCol(source, parseInt(byteMatch[1], 10));
    return { line: pos.line, character: pos.character, message };
  }
  const posMatch = message.match(/\bpos\s+(\d+):\s*/i);
  if (posMatch) {
    const pos = offsetToLineCol(source, parseInt(posMatch[1], 10));
    return { line: pos.line, character: pos.character, message };
  }
  return { line: 0, character: 0, message: message || "Check failed" };
}

module.exports = {
  countLeadingTabs,
  inferCursorTabColumn,
  preparePasteEdit,
  parseDiagnostic,
};
