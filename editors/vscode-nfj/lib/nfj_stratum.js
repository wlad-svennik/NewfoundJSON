"use strict";

const TOKEN_TYPES = [
  "nfjStratum0",
  "nfjStratum1",
  "nfjStratum2",
  "nfjStratum3",
  "nfjStratum4",
  "nfjStratumNegative",
  "nfjStratumMismatch",
  "nfjLowVar",
  "nfjGlobal",
  "nfjBuiltin",
];

const TOKEN_MODIFIERS = ["declaration", "readonly", "modification"];

const TYPE_INDEX = Object.fromEntries(TOKEN_TYPES.map((t, i) => [t, i]));
const MOD_BIT = Object.fromEntries(TOKEN_MODIFIERS.map((m, i) => [m, 1 << i]));

const BUILTINS = new Set([
  "Map",
  "Fold",
  "Filter",
  "Merge",
  "Keys",
  "Join",
  "Flatten",
  "If",
  "And",
  "Or",
  "Not",
  "LT",
  "GT",
  "LE",
  "GE",
]);

const RESERVED_LITERALS = new Set(["true", "false", "null"]);
const CLOSING_FOR = { "{": "}", "[": "]", "(": ")", "<": ">" };
const CLOSERS = new Set(["}", "]", ")", ">"]);

function isAlpha(ch) {
  return (ch >= "a" && ch <= "z") || (ch >= "A" && ch <= "Z");
}

function isDigit(ch) {
  return ch >= "0" && ch <= "9";
}

function isAlnum(ch) {
  return isAlpha(ch) || isDigit(ch);
}

function isLowerStart(ch) {
  return (ch >= "a" && ch <= "z") || ch === "_";
}

function isBinderTok(tok) {
  if (!tok) return false;
  if (tok.kind === "strat") return true;
  return tok.kind === "lower" && !RESERVED_LITERALS.has(tok.text);
}

function isExprStartTok(tok) {
  if (!tok) return false;
  if (["(", "[", "{", "<", "-"].includes(tok.text)) return true;
  return ["string", "num", "bool", "null", "upper", "lower", "strat"].includes(tok.kind);
}

/**
 * Single-pass lexer for `.nfj` preserving 0-based `{ line, character, length }`
 * while skipping `--` line comments and string interiors.
 */
function tokenizeNfj(source) {
  const tokens = [];
  let line = 0;
  let lineStart = 0;
  let i = 0;
  const n = source.length;

  while (i < n) {
    const ch = source[i];
    if (ch === "\r") {
      if (source[i + 1] === "\n") {
        i += 2;
      } else {
        i += 1;
      }
      line += 1;
      lineStart = i;
      continue;
    }
    if (ch === "\n") {
      i += 1;
      line += 1;
      lineStart = i;
      continue;
    }
    if (ch === " " || ch === "\t") {
      i += 1;
      continue;
    }
    if (ch === "-" && source[i + 1] === "-") {
      i += 2;
      while (i < n && source[i] !== "\n" && source[i] !== "\r") {
        i += 1;
      }
      continue;
    }
    const character = i - lineStart;
    if (ch === "\"") {
      const start = i;
      i += 1;
      while (i < n && source[i] !== "\"" && source[i] !== "\n" && source[i] !== "\r") {
        if (source[i] === "\\") {
          i = Math.min(n, i + 2);
        } else {
          i += 1;
        }
      }
      if (i < n && source[i] === "\"") {
        i += 1;
      }
      tokens.push({
        kind: "string",
        text: source.slice(start, i),
        line,
        character,
        length: i - start,
      });
      continue;
    }
    if ((ch === "=" || ch === "!") && source[i + 1] === "=") {
      tokens.push({ kind: "op", text: source.slice(i, i + 2), line, character, length: 2 });
      i += 2;
      continue;
    }
    if (isDigit(ch)) {
      const start = i;
      i += 1;
      while (i < n && isDigit(source[i])) i += 1;
      if (source[i] === "." && isDigit(source[i + 1] || "")) {
        i += 1;
        while (i < n && isDigit(source[i])) i += 1;
      }
      if (source[i] === "e" || source[i] === "E") {
        i += 1;
        if (source[i] === "+" || source[i] === "-") i += 1;
        while (i < n && isDigit(source[i])) i += 1;
      }
      tokens.push({
        kind: "num",
        text: source.slice(start, i),
        line,
        character,
        length: i - start,
      });
      continue;
    }
    if (ch === "$" && isLowerStart(source[i + 1] || "")) {
      const start = i;
      i += 2;
      while (i < n && (isAlnum(source[i]) || source[i] === "_")) i += 1;
      tokens.push({
        kind: "strat",
        text: source.slice(start, i),
        line,
        character,
        length: i - start,
      });
      continue;
    }
    if (isAlpha(ch) || ch === "_") {
      const start = i;
      i += 1;
      while (i < n && (isAlnum(source[i]) || source[i] === "_")) i += 1;
      const text = source.slice(start, i);
      let kind = "lower";
      if (text === "true" || text === "false") kind = "bool";
      else if (text === "null") kind = "null";
      else if (ch >= "A" && ch <= "Z") kind = "upper";
      tokens.push({ kind, text, line, character, length: i - start });
      continue;
    }
    tokens.push({ kind: "punct", text: ch, line, character, length: 1 });
    i += 1;
  }

  return tokens;
}

function stratumTypeForDepth(depth) {
  return depth < 0 ? "nfjStratumNegative" : `nfjStratum${Math.min(4, depth)}`;
}

// Keep each group as a single item in its parent. A nested block has its own
// bindings and statement boundaries, including when it occurs inside an RHS.
function groupTokens(tokens) {
  const root = { text: "", depth: 0, items: [] };
  const stack = [root];
  for (const tok of tokens) {
    const parent = stack[stack.length - 1];
    if (CLOSERS.has(tok.text)) {
      if (CLOSING_FOR[parent.text] === tok.text) {
        parent.endLine = tok.line;
        stack.pop();
      }
      continue;
    }
    parent.items.push(tok);
    if (Object.hasOwn(CLOSING_FOR, tok.text)) {
      tok.depth = parent.depth + (tok.text === "{" ? 1 : tok.text === "<" ? -1 : 0);
      tok.items = [];
      stack.push(tok);
    }
  }
  return root;
}

// Compute expression boundaries, not values or precedence. A prefix and a
// binary operator both need an operand. A grouped operand is already one item.
// At a statement boundary, '-' and '<' on the next line start a new expression.
// Inside an iterator or a condition a newline has no such significance.
function expressionEnds(items) {
  const free = [];
  const stmt = [];
  const conditional = [];
  for (let i = items.length - 1; i >= 0; --i) {
    const t = items[i];
    if (!isExprStartTok(t)) continue;
    if (t.text === "-" || t.text === "<") {
      free[i] = free[i + 1];
      stmt[i] = stmt[i + 1];
      continue;
    }
    let end = i + 1;
    if (t.text === "if") {
      const then = free[i + 1];
      if (items[then]?.text === "(" && items[then + 1]?.text === "else") {
        const otherwise = then + 2;
        const tail = items[otherwise]?.text === "(" ? otherwise + 1 : conditional[otherwise];
        if (tail !== undefined) {
          end = conditional[i] = tail;
        }
      }
    }
    const op = items[end];
    free[i] = stmt[i] = end;
    if (!op || !["+", "-", "*", "/", "==", "!=", "<"].includes(op.text)) continue;
    free[i] = free[end + 1];
    const last = items[end - 1];
    if ((op.text === "-" || op.text === "<") && op.line > (last.endLine ?? last.line)) continue;
    stmt[i] = stmt[end + 1];
  }
  return { free, stmt };
}

// Destructuring patterns are visited once, in source order. Keep this
// iterative so deep arrays in a document can't exhaust the JS call stack.
function patternLeaves(pattern) {
  const todo = [pattern];
  const names = [];
  while (todo.length) {
    const t = todo.pop();
    if (isBinderTok(t)) names.push(t);
    else if (t?.text === "[") {
      for (let i = t.items.length - 1; i >= 0; --i) {
        if (t.items[i].text !== ",") todo.push(t.items[i]);
      }
    } else return null;
  }
  return names;
}

function analyzeNfjStrata(source) {
  const root = groupTokens(tokenizeNfj(source));
  const semanticTokens = [];
  const diagnostics = [];
  const multilineParenBlocks = [];
  const env = new Map();
  const shadowedGlobals = new Set();

  function mark(tok, tokenType, modifiers = 0) {
    const { line, character, length } = tok;
    semanticTokens.push({ line, character, length, tokenType, typeIndex: TYPE_INDEX[tokenType], modifiers });
  }

  function error(tok, message) {
    const { line, character, length } = tok;
    diagnostics.push({ line, character, length, message });
  }

  function use(tok, depth, modifiers = 0) {
    if (tok.kind !== "strat") {
      mark(tok, "nfjLowVar", modifiers);
      return;
    }
    const bound = env.get(tok.text)?.at(-1);
    if (bound === undefined) {
      error(tok, `unbound stratified variable '${tok.text}'`);
    } else if (bound !== depth) {
      error(tok, `stratification clash on '${tok.text}' (bound at D${bound}, used at D${depth})`);
    }
    mark(tok, bound === depth ? stratumTypeForDepth(depth) : "nfjStratumMismatch", modifiers);
  }

  function declare(names, depth, modifiers) {
    const seen = new Set();
    for (const tok of names) {
      if (seen.has(tok.text)) error(tok, `duplicate binder '${tok.text}'`);
      seen.add(tok.text);
      mark(tok, tok.kind === "strat" ? stratumTypeForDepth(depth) : "nfjLowVar", modifiers);
    }
  }

  function activate(frame, names) {
    for (const tok of names) {
      if (tok.kind === "upper") shadowedGlobals.add(tok.text);
      if (tok.kind !== "strat") continue;
      if (!env.has(tok.text)) env.set(tok.text, []);
      env.get(tok.text).push(frame.depth);
      frame.active.push(tok.text);
    }
  }

  function enter(group) {
    const frame = {
      ...group, index: 0, active: [], pending: null,
      block: group === root || group.text === "{" || group.text === "(",
    };
    if (group.loopNames) activate(frame, group.loopNames);
    if (group.text === "(" && group.endLine > group.line) {
      multilineParenBlocks.push({ startLine: group.line, endLine: group.endLine, depth: group.depth });
    }
    return frame;
  }

  const stack = [enter(root)];
  while (stack.length) {
    const frame = stack[stack.length - 1];
    const { items, depth, index: i } = frame;
    if (i >= items.length) {
      for (const name of frame.active) env.get(name).pop();
      stack.pop();
      continue;
    }
    // A declaration does not scope over its own RHS. Defer shadowing until
    // that expression ends, even when it contains another block or lambda.
    if (frame.pending && i === frame.pending.end) {
      activate(frame, frame.pending.names);
      frame.pending = null;
    }
    const t = items[i];
    const next = items[i + 1];
    const after = items[i + 2];
    frame.index++;

    if (frame.block && t.text === "for" && after?.text === "in") {
      const names = patternLeaves(next);
      if (names) {
        declare(names, depth, MOD_BIT.declaration | MOD_BIT.readonly);
        frame.ends ??= expressionEnds(items);
        const body = items[frame.ends.free[i + 3]];
        if (body?.text === "(") body.loopNames = names;
        frame.index = i + 3;
        continue;
      }
    }

    const binding = next?.text === ":" && after?.text === "=";
    if (frame.block && (binding || next?.text === "=")) {
      const global = depth === 0 && stack.length === 1 && t.kind === "upper" && binding;
      const names = global ? [t] : patternLeaves(t);
      if (names) {
        if (binding) {
          if (global) mark(t, "nfjGlobal", MOD_BIT.declaration | MOD_BIT.readonly);
          else declare(names, depth, MOD_BIT.declaration);
          frame.ends ??= expressionEnds(items);
          frame.pending = { end: frame.ends.stmt[i + 3], names };
          frame.index = i + 3;
        } else {
          for (const tok of names) use(tok, depth, MOD_BIT.modification);
          frame.index = i + 2;
        }
        continue;
      }
    }

    if (frame.text === "{" && next?.text === ":" && (i === 0 || items[i - 1].text === ",")) {
      const names = patternLeaves(t);
      if (names) {
        declare(names, depth, MOD_BIT.declaration | MOD_BIT.readonly);
        activate(frame, names);
        frame.index = i + 2;
        continue;
      }
    }

    if (t.items) {
      stack.push(enter(t));
    } else if (t.kind === "upper") {
      mark(t, BUILTINS.has(t.text) && !shadowedGlobals.has(t.text) ? "nfjBuiltin" : "nfjGlobal");
    } else if (t.text === "if" && isExprStartTok(next)) {
      continue;
    } else if (t.text === "else" && items[i - 1]?.text === "(") {
      continue;
    } else if (isBinderTok(t)) {
      use(t, depth);
    }
  }
  return { semanticTokens, diagnostics, multilineParenBlocks };
}

module.exports = {
  TOKEN_TYPES,
  TOKEN_MODIFIERS,
  TYPE_INDEX,
  MOD_BIT,
  tokenizeNfj,
  analyzeNfjStrata,
};
