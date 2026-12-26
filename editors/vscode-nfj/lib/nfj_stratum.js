"use strict";

const TOKEN_TYPES = [
  "nfjStratum0",
  "nfjStratum1",
  "nfjStratum2",
  "nfjStratum3",
  "nfjStratum4",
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
  if (depth < 0) return "nfjStratumMismatch";
  return `nfjStratum${Math.min(4, depth)}`;
}

/**
 * Scan tokens to extract a pattern starting at `idx` followed by one of `stopTexts`
 * (where `":"` only matches standalone `":"` and `":="` matches `":"` followed by `"="`).
 * Returns `{ binderTokens, endIdx, stop }` or `null`.
 */
function matchPatternBefore(tokens, idx, stopModes) {
  const binderTokens = [];
  let pos = idx;
  if (pos >= tokens.length) return null;

  function parsePat() {
    const t = tokens[pos];
    if (!t) return false;
    if (isBinderTok(t)) {
      binderTokens.push(t);
      pos += 1;
      return true;
    }
    if (t.text === "[") {
      pos += 1;
      if (!parsePat()) return false;
      while (pos < tokens.length && tokens[pos].text === ",") {
        pos += 1;
        if (!parsePat()) return false;
      }
      if (pos >= tokens.length || tokens[pos].text !== "]") return false;
      pos += 1;
      return true;
    }
    return false;
  }

  if (!parsePat()) return null;
  const next = tokens[pos];
  if (!next) return null;
  if (stopModes.includes(":=") && next.text === ":" && tokens[pos + 1] && tokens[pos + 1].text === "=") {
    return { binderTokens, endIdx: pos, stop: ":=" };
  }
  if (stopModes.includes(":") && next.text === ":" && (!tokens[pos + 1] || tokens[pos + 1].text !== "=")) {
    return { binderTokens, endIdx: pos, stop: ":" };
  }
  if (stopModes.includes("=") && next.text === "=") {
    return { binderTokens, endIdx: pos, stop: "=" };
  }
  if (stopModes.includes("in") && next.text === "in") {
    return { binderTokens, endIdx: pos, stop: "in" };
  }
  return null;
}

function countTrailingDotFields(tokens, idx) {
  let count = 0;
  let k = idx + 1;
  while (
    k + 1 < tokens.length &&
    tokens[k].text === "." &&
    ["lower", "upper", "bool", "null"].includes(tokens[k + 1].kind)
  ) {
    count += 1;
    k += 2;
  }
  return count;
}

/**
 * Single-pass stratum & scope analysis for ordinary braced `.nfj`:
 * - Tracks `{`/`}` (`+1`/`-1`) and `<`/`>` (`-1`/`+1`) outside strings/comments.
 * - Colors `$high` binders/uses by stratum depth (`D0`-`D4`), distinguishes `low`
 *   and `UPPER` globals/built-ins, and flags `$high` stratum mismatches immediately.
 * - Collects multi-line `( ... )` spans for `0`-shift visual rail decorations.
 */
function analyzeNfjStrata(source) {
  const tokens = tokenizeNfj(source);
  const semanticTokens = [];
  const diagnostics = [];
  const multilineParenBlocks = [];

  // Per-name stack of `{ isStrat, depth }` bindings.
  const env = new Map();
  const shadowedGlobals = new Set();

  function pushBinding(tok, depth, frameNames, modMask) {
    if (frameNames.has(tok.text)) {
      diagnostics.push({
        line: tok.line,
        character: tok.character,
        length: tok.length,
        message: `duplicate binder '${tok.text}'`,
      });
    } else {
      frameNames.add(tok.text);
    }
    const isStrat = tok.kind === "strat";
    const typeName = isStrat ? stratumTypeForDepth(depth) : "nfjLowVar";
    if (isStrat && depth < 0) {
      diagnostics.push({
        line: tok.line,
        character: tok.character,
        length: tok.length,
        message: `stratified binder '${tok.text}' cannot be introduced at negative stratum (${depth})`,
      });
    }
    semanticTokens.push({
      line: tok.line,
      character: tok.character,
      length: tok.length,
      tokenType: typeName,
      typeIndex: TYPE_INDEX[typeName],
      modifiers: modMask,
    });
    return { name: tok.text, isStrat, depth };
  }

  function activateBindings(entries, scopeList) {
    for (const entry of entries) {
      if (!env.has(entry.name)) env.set(entry.name, []);
      env.get(entry.name).push(entry);
      scopeList.push(entry.name);
    }
  }

  function popScopeList(scopeList) {
    for (let j = scopeList.length - 1; j >= 0; j -= 1) {
      const stack = env.get(scopeList[j]);
      if (stack && stack.length > 0) stack.pop();
    }
    scopeList.length = 0;
  }

  const bracketStack = [];
  const letStack = [];
  let pendingForBinders = null;
  let pendingBlockBinders = null;
  let pendingTopGlobal = null;
  let depth = 0;
  let slotEmpty = true;
  const declaredTokenIndices = new Set();
  const modifiedTokenIndices = new Set();

  function popLetsAtOrAbove(minBracketDepth, onlyInBody) {
    while (letStack.length > 0) {
      const top = letStack[letStack.length - 1];
      if (top.bracketDepth < minBracketDepth) break;
      if (onlyInBody && top.bracketDepth === minBracketDepth && top.phase !== "inBody") break;
      letStack.pop();
      popScopeList(top.activeNames);
    }
  }

  for (let i = 0; i < tokens.length; i += 1) {
    const tok = tokens[i];
    const prev = i > 0 ? tokens[i - 1] : null;
    const next = i + 1 < tokens.length ? tokens[i + 1] : null;

    // Top-level global definition `UPPER = rhs;`
    if (
      bracketStack.length === 0 &&
      letStack.length === 0 &&
      slotEmpty &&
      tok.kind === "upper" &&
      next &&
      next.text === "="
    ) {
      semanticTokens.push({
        line: tok.line,
        character: tok.character,
        length: tok.length,
        tokenType: "nfjGlobal",
        typeIndex: TYPE_INDEX.nfjGlobal,
        modifiers: MOD_BIT.declaration | MOD_BIT.readonly,
      });
      pendingTopGlobal = tok.text;
      slotEmpty = false;
      continue;
    }

    // Postfix `.field` property token is a string key, not a variable reference.
    if (prev && prev.text === "." && ["lower", "upper", "bool", "null"].includes(tok.kind)) {
      slotEmpty = false;
      continue;
    }

    // Already processed as part of a pre-scanned binder pattern.
    if (declaredTokenIndices.has(i)) {
      slotEmpty = false;
      continue;
    }

    if (modifiedTokenIndices.has(i)) {
      const effectiveDepth = depth - countTrailingDotFields(tokens, i);
      if (tok.kind === "strat") {
        const stack = env.get(tok.text);
        const bound = stack && stack.length > 0 ? stack[stack.length - 1] : null;
        if (!bound) {
          diagnostics.push({
            line: tok.line,
            character: tok.character,
            length: tok.length,
            message: `unbound stratified variable '${tok.text}'`,
          });
          semanticTokens.push({
            line: tok.line,
            character: tok.character,
            length: tok.length,
            tokenType: "nfjStratumMismatch",
            typeIndex: TYPE_INDEX.nfjStratumMismatch,
            modifiers: MOD_BIT.modification,
          });
        } else if (bound.depth !== effectiveDepth) {
          diagnostics.push({
            line: tok.line,
            character: tok.character,
            length: tok.length,
            message: `stratification clash on '${tok.text}' (bound at D${bound.depth}, used at D${effectiveDepth})`,
          });
          semanticTokens.push({
            line: tok.line,
            character: tok.character,
            length: tok.length,
            tokenType: "nfjStratumMismatch",
            typeIndex: TYPE_INDEX.nfjStratumMismatch,
            modifiers: MOD_BIT.modification,
          });
        } else {
          const tName = stratumTypeForDepth(effectiveDepth);
          semanticTokens.push({
            line: tok.line,
            character: tok.character,
            length: tok.length,
            tokenType: tName,
            typeIndex: TYPE_INDEX[tName],
            modifiers: MOD_BIT.modification,
          });
        }
      } else {
        semanticTokens.push({
          line: tok.line,
          character: tok.character,
          length: tok.length,
          tokenType: "nfjLowVar",
          typeIndex: TYPE_INDEX.nfjLowVar,
          modifiers: MOD_BIT.modification,
        });
      }
      slotEmpty = false;
      continue;
    }

    // Openers `{`, `(`, `[`, `<`
    if (Object.prototype.hasOwnProperty.call(CLOSING_FOR, tok.text)) {
      const openDepth = depth;
      if (tok.text === "{") depth += 1;
      else if (tok.text === "<") depth -= 1;

      const frame = {
        open: tok.text,
        close: CLOSING_FOR[tok.text],
        openLine: tok.line,
        openChar: tok.character,
        openDepth,
        innerDepth: depth,
        activeNames: [],
      };
      bracketStack.push(frame);

      if (tok.text === "(" && pendingForBinders && pendingForBinders.bracketDepth === bracketStack.length - 1) {
        activateBindings(pendingForBinders.entries, frame.activeNames);
        pendingForBinders = null;
      }

      // Check for lambda `{ pat: body }` immediately at `{`
      if (tok.text === "{") {
        const pat = matchPatternBefore(tokens, i + 1, [":"]);
        if (pat) {
          const seen = new Set();
          const entries = [];
          for (const bTok of pat.binderTokens) {
            for (let idx = i + 1; idx < pat.endIdx; idx += 1) {
              if (tokens[idx] === bTok) declaredTokenIndices.add(idx);
            }
            entries.push(pushBinding(bTok, depth, seen, MOD_BIT.declaration | MOD_BIT.readonly));
          }
          activateBindings(entries, frame.activeNames);
        }
      }

      // Check for block step `pat = rhs;` or `pat := rhs` immediately after `(`
      if (tok.text === "(") {
        const pat = matchPatternBefore(tokens, i + 1, ["=", ":="]);
        if (pat) {
          if (pat.stop === "=") {
            const seen = new Set();
            const entries = [];
            for (const bTok of pat.binderTokens) {
              for (let idx = i + 1; idx < pat.endIdx; idx += 1) {
                if (tokens[idx] === bTok) declaredTokenIndices.add(idx);
              }
              entries.push(pushBinding(bTok, depth, seen, MOD_BIT.declaration));
            }
            pendingBlockBinders = { bracketDepth: bracketStack.length, entries };
          } else {
            for (const bTok of pat.binderTokens) {
              for (let idx = i + 1; idx < pat.endIdx; idx += 1) {
                if (tokens[idx] === bTok) modifiedTokenIndices.add(idx);
              }
            }
          }
        }
      }

      slotEmpty = true;
      continue;
    }

    // Closers `}`, `)`, `]`, `>`
    if (CLOSERS.has(tok.text)) {
      popLetsAtOrAbove(bracketStack.length, false);
      if (bracketStack.length > 0 && bracketStack[bracketStack.length - 1].close === tok.text) {
        const frame = bracketStack.pop();
        popScopeList(frame.activeNames);
        if (frame.open === "(" && tok.line > frame.openLine) {
          multilineParenBlocks.push({
            startLine: frame.openLine,
            endLine: tok.line,
            depth: frame.openDepth,
          });
        }
        depth = frame.openDepth;
      } else {
        if (tok.text === "}") depth -= 1;
        else if (tok.text === ">") depth += 1;
      }
      slotEmpty = false;
      continue;
    }

    // Comma `,`: closes any `let ... in body` at this bracket depth; inside `{...}`, may precede fallback `pat: body`.
    if (tok.text === ",") {
      popLetsAtOrAbove(bracketStack.length, true);
      if (bracketStack.length > 0 && bracketStack[bracketStack.length - 1].open === "{") {
        const frame = bracketStack[bracketStack.length - 1];
        const pat = matchPatternBefore(tokens, i + 1, [":"]);
        if (pat) {
          const seen = new Set();
          const entries = [];
          for (const bTok of pat.binderTokens) {
            for (let idx = i + 1; idx < pat.endIdx; idx += 1) {
              if (tokens[idx] === bTok) declaredTokenIndices.add(idx);
            }
            entries.push(pushBinding(bTok, depth, seen, MOD_BIT.declaration | MOD_BIT.readonly));
          }
          activateBindings(entries, frame.activeNames);
        }
      }
      slotEmpty = true;
      continue;
    }

    // Semicolon `;`
    if (tok.text === ";") {
      popLetsAtOrAbove(bracketStack.length, true);

      if (bracketStack.length === 0 && letStack.length === 0 && pendingTopGlobal) {
        shadowedGlobals.add(pendingTopGlobal);
        pendingTopGlobal = null;
      }

      // If inside `let b1 = e1; b2 = e2 in ...` bindings phase:
      const topLet = letStack.length > 0 ? letStack[letStack.length - 1] : null;
      if (topLet && topLet.bracketDepth === bracketStack.length && topLet.phase === "bindings") {
        activateBindings(topLet.pending, topLet.activeNames);
        topLet.pending = [];
        const pat = matchPatternBefore(tokens, i + 1, ["="]);
        if (pat) {
          const seen = new Set();
          for (const bTok of pat.binderTokens) {
            for (let idx = i + 1; idx < pat.endIdx; idx += 1) {
              if (tokens[idx] === bTok) declaredTokenIndices.add(idx);
            }
            topLet.pending.push(pushBinding(bTok, depth, seen, MOD_BIT.declaration | MOD_BIT.readonly));
          }
        }
        slotEmpty = true;
        continue;
      }

      // Inside `( ... )` block: activate previous `pat = rhs;` and scan next step for `pat = rhs` / `pat := rhs`.
      if (bracketStack.length > 0 && bracketStack[bracketStack.length - 1].open === "(") {
        const frame = bracketStack[bracketStack.length - 1];
        if (pendingBlockBinders && pendingBlockBinders.bracketDepth === bracketStack.length) {
          activateBindings(pendingBlockBinders.entries, frame.activeNames);
          pendingBlockBinders = null;
        }
        const pat = matchPatternBefore(tokens, i + 1, ["=", ":="]);
        if (pat) {
          if (pat.stop === "=") {
            const seen = new Set();
            const entries = [];
            for (const bTok of pat.binderTokens) {
              for (let idx = i + 1; idx < pat.endIdx; idx += 1) {
                if (tokens[idx] === bTok) declaredTokenIndices.add(idx);
              }
              entries.push(pushBinding(bTok, depth, seen, MOD_BIT.declaration));
            }
            pendingBlockBinders = { bracketDepth: bracketStack.length, entries };
          } else {
            for (const bTok of pat.binderTokens) {
              for (let idx = i + 1; idx < pat.endIdx; idx += 1) {
                if (tokens[idx] === bTok) modifiedTokenIndices.add(idx);
              }
            }
          }
        }
      }

      slotEmpty = true;
      continue;
    }

    // Contextual `let pat = rhs in body`
    if (slotEmpty && tok.text === "let") {
      const pat = matchPatternBefore(tokens, i + 1, ["="]);
      if (pat) {
        const seen = new Set();
        const pending = [];
        for (const bTok of pat.binderTokens) {
          for (let idx = i + 1; idx < pat.endIdx; idx += 1) {
            if (tokens[idx] === bTok) declaredTokenIndices.add(idx);
          }
          pending.push(pushBinding(bTok, depth, seen, MOD_BIT.declaration | MOD_BIT.readonly));
        }
        letStack.push({
          bracketDepth: bracketStack.length,
          phase: "bindings",
          pending,
          activeNames: [],
        });
        slotEmpty = false;
        continue;
      }
    }

    // Contextual `in` closing `let` bindings or `for pat in iter`
    if (tok.text === "in") {
      const topLet = letStack.length > 0 ? letStack[letStack.length - 1] : null;
      if (topLet && topLet.bracketDepth === bracketStack.length && topLet.phase === "bindings") {
        activateBindings(topLet.pending, topLet.activeNames);
        topLet.pending = [];
        topLet.phase = "inBody";
        slotEmpty = true;
        continue;
      }
      if (pendingForBinders && pendingForBinders.awaitingIn && pendingForBinders.bracketDepth === bracketStack.length) {
        pendingForBinders.awaitingIn = false;
        slotEmpty = true;
        continue;
      }
    }

    // Contextual `for pat in iter ( body )` inside `( ... )`
    if (
      slotEmpty &&
      tok.text === "for" &&
      bracketStack.length > 0 &&
      bracketStack[bracketStack.length - 1].open === "("
    ) {
      const pat = matchPatternBefore(tokens, i + 1, ["in"]);
      if (pat) {
        const seen = new Set();
        const entries = [];
        for (const bTok of pat.binderTokens) {
          for (let idx = i + 1; idx < pat.endIdx; idx += 1) {
            if (tokens[idx] === bTok) declaredTokenIndices.add(idx);
          }
          entries.push(pushBinding(bTok, depth, seen, MOD_BIT.declaration | MOD_BIT.readonly));
        }
        pendingForBinders = {
          bracketDepth: bracketStack.length,
          awaitingIn: true,
          entries,
        };
        slotEmpty = false;
        continue;
      }
    }

    // Contextual `if` / `else` keywords
    if (
      tok.text === "if" &&
      (slotEmpty || (prev && prev.text === "else")) &&
      isExprStartTok(next)
    ) {
      slotEmpty = true;
      continue;
    }
    if (tok.text === "else" && prev && prev.text === ")") {
      slotEmpty = true;
      continue;
    }

    // Variable & global uses
    if (tok.kind === "upper") {
      const isBuiltin = BUILTINS.has(tok.text) && !shadowedGlobals.has(tok.text);
      const tName = isBuiltin ? "nfjBuiltin" : "nfjGlobal";
      semanticTokens.push({
        line: tok.line,
        character: tok.character,
        length: tok.length,
        tokenType: tName,
        typeIndex: TYPE_INDEX[tName],
        modifiers: 0,
      });
      slotEmpty = false;
      continue;
    }

    if (tok.kind === "strat") {
      const effectiveDepth = depth - countTrailingDotFields(tokens, i);
      const stack = env.get(tok.text);
      const bound = stack && stack.length > 0 ? stack[stack.length - 1] : null;
      if (!bound) {
        diagnostics.push({
          line: tok.line,
          character: tok.character,
          length: tok.length,
          message: `unbound stratified variable '${tok.text}'`,
        });
        semanticTokens.push({
          line: tok.line,
          character: tok.character,
          length: tok.length,
          tokenType: "nfjStratumMismatch",
          typeIndex: TYPE_INDEX.nfjStratumMismatch,
          modifiers: 0,
        });
      } else if (bound.depth !== effectiveDepth) {
        diagnostics.push({
          line: tok.line,
          character: tok.character,
          length: tok.length,
          message: `stratification clash on '${tok.text}' (bound at D${bound.depth}, used at D${effectiveDepth})`,
        });
        semanticTokens.push({
          line: tok.line,
          character: tok.character,
          length: tok.length,
          tokenType: "nfjStratumMismatch",
          typeIndex: TYPE_INDEX.nfjStratumMismatch,
          modifiers: 0,
        });
      } else {
        const tName = stratumTypeForDepth(effectiveDepth);
        semanticTokens.push({
          line: tok.line,
          character: tok.character,
          length: tok.length,
          tokenType: tName,
          typeIndex: TYPE_INDEX[tName],
          modifiers: 0,
        });
      }
      slotEmpty = false;
      continue;
    }

    if (tok.kind === "lower") {
      semanticTokens.push({
        line: tok.line,
        character: tok.character,
        length: tok.length,
        tokenType: "nfjLowVar",
        typeIndex: TYPE_INDEX.nfjLowVar,
        modifiers: 0,
      });
      slotEmpty = false;
      continue;
    }

    slotEmpty = [":", "="].includes(tok.text);
  }

  semanticTokens.sort((a, b) => (a.line !== b.line ? a.line - b.line : a.character - b.character));

  return {
    semanticTokens,
    diagnostics,
    multilineParenBlocks,
  };
}

module.exports = {
  TOKEN_TYPES,
  TOKEN_MODIFIERS,
  TYPE_INDEX,
  MOD_BIT,
  tokenizeNfj,
  analyzeNfjStrata,
};
