#!/usr/bin/env python3
# Copyright (c) 2026 R. Gutin
# SPDX-License-Identifier: BSD-3-Clause
#
# Redistribution and use in source and binary forms, with or without
# modification, are permitted provided that the following conditions are met:
#
# 1. Redistributions of source code must retain the above copyright notice, this
#    list of conditions and the following disclaimer.
#
# 2. Redistributions in binary form must reproduce the above copyright notice,
#    this list of conditions and the following disclaimer in the documentation
#    and/or other materials provided with the distribution.
#
# 3. Neither the name of the copyright holder nor the names of its
#    contributors may be used to endorse or promote products derived from
#    this software without specific prior written permission.
#
# THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS"
# AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE
# IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE ARE
# DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR CONTRIBUTORS BE LIABLE
# FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL
# DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR
# SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER
# CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY,
# OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
# OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.

"""
NewfoundJSON: A JSON expression language inspired by NF + AxCount.

- Plain lowercase variables (x) hold finitary JSON values and can occur at any level.
- $-prefixed variables ($f): higher-order variables (strictly stratified in O(n)).
- Uppercase names (BASE): top-level acyclic definitions and built-in combinators.
- Bare primitive operators: ==, !=, +, -, *, /, unary -.
- Prefix application associates to the right: <f> <g> x means <f> (<g> x).
- Infix calls a <f> b pass [a, b] to f.
- <Keys> obj lists distinct explicit keys in insertion order.
- <Join> [separator, strings] joins an array of strings.
- <Flatten> rows concatenates one layer at a global definition or the final result.
- Local bindings and updates: (sum := 0; for x in xs (sum = sum + x); sum).
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass, field
import json
import math
import re
import sys
from typing import Any, TypeGuard

# =============================================================================
# 1. Lexer & Exceptions
# =============================================================================

@dataclass(frozen=True)
class Token:
    kind: str  # "{", "}", "<", ">", "(", ")", "[", "]", ":", ",", ";", "=", "STRING", "NUM", "BOOL", "NULL", "LOWER", "STRAT", "UPPER", "OP", "EOF"
    text: str
    pos: int
    nl: bool = field(default=False, compare=False, repr=False)
    line: int = field(default=0, compare=False, repr=False)


TOKEN_SPEC = re.compile(
    r"""
    (?P<WS>      \s+ )
  | (?P<COMMENT> --[^\r\n]* )
  | (?P<STRING>  "(?:\\.|[^"\\])*" )
  | (?P<NUM>     (?:0|[1-9][0-9]*)(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)? )
  | (?P<OP>      ==|!=|[+\-*/] )
  | (?P<STRAT>   \$[a-z_][A-Za-z0-9_]* )
  | (?P<PUNCT>   [{}()<>\[\]:,;=])
  | (?P<IDENT>   [A-Za-z_][A-Za-z0-9_]* )
    """,
    re.VERBOSE,
)


class NewfoundJSONErr(Exception):
    pass


class SyntaxErr(NewfoundJSONErr):
    pass


class StratErr(NewfoundJSONErr):
    pass


class PurityErr(NewfoundJSONErr):
    pass


class SandboxErr(NewfoundJSONErr):
    pass


class EvalErr(NewfoundJSONErr):
    pass


class BudgetErr(EvalErr):
    pass


@dataclass
class Budget:
    """Counters for a single run. These limits do not provide process isolation."""
    max_input_bytes: int = 65_536
    max_tokens: int = 2_000
    max_nesting: int = 64
    max_steps: int = 5_000
    max_alloc_nodes: int = 20_000
    max_output_nodes: int = 2_000
    max_eval_depth: int = 128
    max_int_bits: int = 128
    max_string_bytes: int = field(default=1_048_576, kw_only=True)

    steps: int = 0
    alloc_nodes: int = 0
    string_bytes: int = 0

    def tick(self, n: int = 1) -> None:
        self.steps += n
        if self.steps > self.max_steps:
            raise BudgetErr(f"step budget exceeded ({self.max_steps} steps)")

    def alloc(self, n: int = 1) -> None:
        self.alloc_nodes += n
        if self.alloc_nodes > self.max_alloc_nodes:
            raise BudgetErr(f"allocation budget exceeded ({self.max_alloc_nodes} nodes)")

    def check_int(self, val: int | float) -> None:
        if isinstance(val, int) and not isinstance(val, bool) and val.bit_length() > self.max_int_bits:
            raise BudgetErr(f"integer bit-width exceeded ({self.max_int_bits} bits)")

    def charge_string(self, s: str, copies: int = 1) -> None:
        """Count cumulative Keys/Join payloads before allocating a joined string."""
        if copies <= 0:
            return
        # Count UTF-8 bytes without allocating an encoded copy of a long key.
        size = len(s) if s.isascii() else sum(
            1 + (c >= 0x80) + (c >= 0x800) + (c >= 0x10000) for c in map(ord, s)
        )
        self.string_bytes += copies * size
        if self.string_bytes > self.max_string_bytes:
            raise BudgetErr(f"string budget exceeded ({self.max_string_bytes} UTF-8 bytes)")


def _check_input_size(src: str, budget: Budget | None) -> None:
    if budget is None:
        return
    limit = budget.max_input_bytes
    try:
        too_large = len(src) > limit or len(src.encode("utf-8")) > limit
    except UnicodeEncodeError as exc:
        raise SyntaxErr(f"pos {exc.start}: unpaired Unicode surrogate in source") from exc
    if too_large:
        raise SandboxErr(f"input size limit exceeded ({limit} bytes)")


def lex(src: str, max_tokens: int | None = None) -> list[Token]:
    tokens: list[Token] = []
    pos = 0
    pending_nl = False
    line = 0
    while pos < len(src):
        m = TOKEN_SPEC.match(src, pos)
        if not m:
            raise SyntaxErr(f"pos {pos}: unexpected character {src[pos]!r}")
        kind = m.lastgroup
        text = m.group()
        if kind == "WS":
            k = 0
            while k < len(text):
                ch = text[k]
                if ch == "\r":
                    line += 1
                    pending_nl = True
                    if k + 1 < len(text) and text[k + 1] == "\n":
                        k += 2
                        continue
                elif ch == "\n":
                    line += 1
                    pending_nl = True
                k += 1
        elif kind == "COMMENT":
            pass
        elif kind == "PUNCT":
            tokens.append(Token(text, text, pos, nl=pending_nl, line=line))
            pending_nl = False
        elif kind == "IDENT":
            if text in ("true", "false"):
                tokens.append(Token("BOOL", text, pos, nl=pending_nl, line=line))
            elif text == "null":
                tokens.append(Token("NULL", text, pos, nl=pending_nl, line=line))
            elif text[0].isupper():
                tokens.append(Token("UPPER", text, pos, nl=pending_nl, line=line))
            else:
                tokens.append(Token("LOWER", text, pos, nl=pending_nl, line=line))
            pending_nl = False
        else:
            tokens.append(Token(kind, text, pos, nl=pending_nl, line=line))
            pending_nl = False
        if max_tokens is not None and len(tokens) > max_tokens:
            raise SandboxErr(f"token limit exceeded ({max_tokens} tokens)")
        pos = m.end()
    tokens.append(Token("EOF", "", pos, nl=pending_nl, line=line))
    return tokens


# =============================================================================
# 2. AST & Pretty-Printer
# =============================================================================

@dataclass(frozen=True)
class Var:
    name: str
    is_global: bool = False
    is_strat: bool = False
    pos: int = field(default=-1, compare=False, repr=False)


@dataclass(frozen=True, eq=False)
class Lit:
    val: Any  # str | int | float | bool | None

    # Keep booleans distinct from numbers even inside dataclass containers.
    def __eq__(self, other: object) -> bool:
        return isinstance(other, Lit) and type(self.val) is type(other.val) and self.val == other.val

    def __hash__(self) -> int:
        return hash((type(self.val), self.val))


@dataclass(frozen=True)
class UnaryOp:
    op: str
    operand: Expr


@dataclass(frozen=True)
class BinOp:
    op: str
    left: Expr
    right: Expr


@dataclass(frozen=True)
class Array:
    items: tuple[Expr, ...]


@dataclass(frozen=True)
class PVar:
    name: str
    is_strat: bool = False
    pos: int = field(default=-1, compare=False, repr=False)


@dataclass(frozen=True)
class PTuple:
    pats: tuple[Pat, ...]


Pat = PVar | PTuple


@dataclass(frozen=True)
class Obj:
    pairs: tuple[tuple[str, Expr], ...]
    fallback: tuple[Pat, Expr] | None = None


@dataclass(frozen=True)
class Lam:
    pat: Pat
    body: Expr


@dataclass(frozen=True)
class App:
    fn: Expr
    arg: Expr


Expr = Var | Lit | UnaryOp | BinOp | Array | Obj | Lam | App


@dataclass(frozen=True)
class Program:
    defs: tuple[tuple[str, Expr, tuple[Token, ...]], ...]
    expr: Expr
    expr_tokens: tuple[Token, ...]


def fmt_pat(p: Pat) -> str:
    if isinstance(p, PVar):
        return p.name
    return "[" + ", ".join(fmt_pat(x) for x in p.pats) + "]"


def fmt(e: Expr) -> str:
    if isinstance(e, Var):
        return e.name.removesuffix("#global") if e.is_global else e.name
    if isinstance(e, Lit):
        return json.dumps(e.val)
    if isinstance(e, UnaryOp):
        inner = fmt(e.operand)
        # Two consecutive minus signs would start a comment.
        return f"-({inner})" if inner.startswith("-") or isinstance(e.operand, (BinOp, App)) else f"-{inner}"
    if isinstance(e, BinOp):
        return f"({fmt(e.left)} {e.op} {fmt(e.right)})"
    if isinstance(e, Array):
        return "[" + ", ".join(fmt(x) for x in e.items) + "]"
    if isinstance(e, Obj):
        parts = [f"{json.dumps(k)}: {fmt(v)}" for k, v in e.pairs]
        if e.fallback is not None:
            fb_pat, fb_body = e.fallback
            parts.append(f"{fmt_pat(fb_pat)}: {fmt(fb_body)}")
        return "{" + ", ".join(parts) + "}"
    if isinstance(e, Lam):
        return "{" + f"{fmt_pat(e.pat)}: {fmt(e.body)}" + "}"
    if isinstance(e, App):
        if (isinstance(e.fn, Lam) and e.fn.pat == PVar("") and
                isinstance(e.arg, Obj) and len(e.arg.pairs) == 1):
            return "{" + fmt(e.arg.pairs[0][1]) + "}"
        # Prefix calls group to the right. BinOp already supplies its own parentheses.
        return f"<{fmt(e.fn)}> {fmt(e.arg)}"
    raise TypeError(e)


# =============================================================================
# 3. Pre-Parse Token Guard (Sandbox & Nesting Cap)
# =============================================================================

OPENERS = {"{", "(", "[", "<"}
CLOSERS = {"}", ")", "]", ">"}


def precheck_tokens(
    tokens: list[Token], *, sandbox: bool, max_nesting: int | None
) -> None:
    """Runs before recursive-descent parsing to prevent stack overflow and enforce sandbox mode."""
    nesting = 0
    for tok in tokens:
        if sandbox and tok.kind == "STRAT":
            raise SandboxErr(
                f"pos {tok.pos}: higher-order variable '{tok.text}' is forbidden in sandbox mode"
            )
        if tok.kind in OPENERS:
            nesting += 1
            if max_nesting is not None and nesting > max_nesting:
                raise SandboxErr(f"pos {tok.pos}: nesting depth exceeded ({max_nesting})")
        elif tok.kind in CLOSERS:
            nesting = max(0, nesting - 1)


# =============================================================================
# 4. Recursive-Descent Parser
#    Precedence (loosest -> tightest):
#      <Or> < <And> < == != <LT> <GT> <LE> <GE> < + - < * / < <f> infix < <f> prefix / unary -
# =============================================================================

CMP_GLOBALS = {"LT", "GT", "LE", "GE"}
LOW_INFIX_GLOBALS = CMP_GLOBALS | {"And", "Or"}
SHADOWABLE_BUILTINS = {"Fold", "Filter", "Keys", "Join", "Flatten"}
# Flatten is an eager root operation. It never denotes a callable value.
BUILTINS = ({"If", "And", "Or", "Not", "Map", "Merge"} | CMP_GLOBALS
            | (SHADOWABLE_BUILTINS - {"Flatten"}))
FLATTEN_PLACEMENT = "Flatten must cover a whole global definition or the final result"
EXPR_START_KINDS = {
    "(", "[", "{", "<", "STRING", "NUM", "BOOL", "NULL", "UPPER", "LOWER", "STRAT",
}


def pattern_names(pat: Pat):
    """Yield leaves in source order, including their level and position."""
    if isinstance(pat, PVar):
        yield pat
    else:
        for p in pat.pats:
            yield from pattern_names(p)


@dataclass
class _Block:
    """A sequence of rebindings and the names written outside this scope."""
    steps: list[tuple[Pat, Expr]] = field(default_factory=list)
    declared: set[str] = field(default_factory=set)
    writes: dict[str, PVar] = field(default_factory=dict)

    def bind(self, pat: Pat, rhs: Expr, update: bool) -> None:
        pvars = list(pattern_names(pat))
        if update:
            for x in pvars:
                if x.name not in self.declared:
                    self.writes.setdefault(x.name, x)
        else:
            for x in pvars:
                if x.name in self.declared or x.name in self.writes:
                    raise SyntaxErr(f"pos {x.pos}: already bound or updated '{x.name}', use '=' to update")
            for x in pvars:
                self.declared.add(x.name)
        self.steps.append((pat, rhs))

    def finish(self, result: Expr) -> Expr:
        for pat, rhs in reversed(self.steps):
            result = App(Lam(pat, result), rhs)
        return result

    def loop(self, item: Pat, items: Expr, body: _Block, budget: Budget | None) -> None:
        for x in pattern_names(item):
            if x.name in body.writes or x.name in body.declared:
                raise SyntaxErr(f"pos {x.pos}: loop item '{x.name}' is read-only")
        if not body.writes:
            raise SyntaxErr("a for body must update an enclosing local")
        # A single value stays unboxed. Several writes form one simultaneous
        # tuple rebinding. Each right-hand side remains in the core just once.
        names = tuple(body.writes.values())
        if budget:
            budget.alloc(10 + 3 * len(names))
        # The initial state and the body result refer to different bindings.
        # Give each occurrence its own node for lexical site numbering.
        def read_state() -> Expr:
            values = tuple(Var(x.name, is_strat=x.is_strat, pos=x.pos) for x in names)
            return values[0] if len(names) == 1 else Array(values)
        state: Pat = names[0] if len(names) == 1 else PTuple(names)
        step = Lam(PTuple((state, item)), body.finish(read_state()))
        folded = App(App(Var("Fold", is_global=True), step), Array((read_state(), items)))
        self.bind(state, folded, True)

    def branch(
        self, cond: Expr, then_block: _Block, else_block: _Block | None, budget: Budget | None
    ) -> None:
        if else_block is not None and (
            (then_block.writes.keys() & else_block.declared)
            or (else_block.writes.keys() & then_block.declared)
        ):
            raise SyntaxErr("branch local shadows an updated outer local")
        writes = dict(then_block.writes)
        if else_block is not None:
            for name, pvar in else_block.writes.items():
                writes.setdefault(name, pvar)
        if not writes:
            raise SyntaxErr("an if step must update an enclosing local")
        names = tuple(writes.values())
        if budget:
            budget.alloc(8 + 3 * len(names))
        def read_state() -> Expr:
            values = tuple(Var(x.name, is_strat=x.is_strat, pos=x.pos) for x in names)
            return values[0] if len(names) == 1 else Array(values)
        state: Pat = names[0] if len(names) == 1 else PTuple(names)
        then_expr = then_block.finish(read_state())
        else_expr = else_block.finish(read_state()) if else_block is not None else read_state()
        branched = App(Var("If", is_global=True), Array((cond, then_expr, else_expr)))
        self.bind(state, branched, True)


class Parser:
    def __init__(self, tokens: list[Token], budget: Budget | None = None):
        # Earlier definitions can shadow primitives added after launch.
        self.shadowed: set[str] = set()
        self.tokens = tokens
        self.budget = budget
        self.i = 0
        self.implicit_semi_lines: list[int] = []

    def json_literal(self, tok: Token) -> Any:
        if self.budget and tok.kind == "NUM" and tok.text.isdigit():
            # An integer with more decimal digits than the bit limit cannot fit.
            if len(tok.text) > self.budget.max_int_bits:
                raise BudgetErr(f"integer bit-width exceeded ({self.budget.max_int_bits} bits)")
        try:
            value = json.loads(tok.text)
        except ValueError as exc:
            raise SyntaxErr(f"pos {tok.pos}: invalid JSON literal ({exc})") from exc
        # json.loads combines valid escaped pairs but leaves lone surrogates
        # in the result. Native strings contain only Unicode scalar values.
        if isinstance(value, str) and not value.isascii() and re.search(r"[\ud800-\udfff]", value):
            raise SyntaxErr(f"pos {tok.pos}: unpaired Unicode surrogate in string")
        if isinstance(value, float) and not math.isfinite(value):
            raise SyntaxErr(f"pos {tok.pos}: number out of range")
        if self.budget and tok.kind == "NUM":
            self.budget.check_int(value)
        return value

    def peek(self, offset: int = 0) -> Token:
        idx = min(self.i + offset, len(self.tokens) - 1)
        return self.tokens[idx]

    def eat(self, kind: str) -> Token:
        tok = self.peek()
        if tok.kind != kind:
            raise SyntaxErr(f"pos {tok.pos}: expected {kind!r}, got {tok.kind!r} ({tok.text!r})")
        self.i += 1
        return tok

    def _peek_named_global(self, names: set[str]) -> bool:
        t0, t1, t2 = self.peek(0), self.peek(1), self.peek(2)
        return t0.kind == "<" and t1.kind == "UPPER" and t1.text in names and t2.kind == ">"

    def _eat_named_global(self) -> str:
        self.eat("<")
        name = self.eat("UPPER").text
        self.eat(">")
        return name

    def _can_continue_nl(self, mode: str) -> bool:
        # A complete RHS ends before a prefix call or unary minus. Put a
        # binary operator at the end of the line to continue an assignment.
        tok = self.peek()
        return (not tok.nl or mode == "free" or
                (tok.kind == "OP" and tok.text != "-"))

    def _parse_block_body(self) -> Expr:
        block = self.parse_steps(body=False)
        if block.writes:
            x = next(iter(block.writes.values()))
            raise SyntaxErr(f"pos {x.pos}: '{x.name}' needs a local ':=' before '='")
        result = self.parse_expr("free")
        return block.finish(result)

    def parse_program(self) -> Program:
        defs: list[tuple[str, Expr, tuple[Token, ...]]] = []
        while self.peek(0).kind == "UPPER" and (
            (self.peek(1).kind == ":" and self.peek(2).kind == "=")
            or self.peek(1).kind == "="
        ):
            name_tok = self.eat("UPPER")
            if name_tok.text in BUILTINS and name_tok.text not in SHADOWABLE_BUILTINS:
                raise SyntaxErr(f"pos {name_tok.pos}: cannot redefine built-in '{name_tok.text}'")
            if self.peek().kind == "=":
                raise SyntaxErr(f"pos {self.peek().pos}: expected ':=' after '{name_tok.text}'")
            self.eat(":")
            self.eat("=")
            start = self.i
            rhs = self.parse_expr("stmt")
            end = self.i
            if self.peek().kind == ";":
                self.eat(";")
            elif self.peek().nl:
                if self.peek().kind != "EOF":
                    self.implicit_semi_lines.append(self.tokens[self.i - 1].line)
            else:
                tok = self.peek()
                raise SyntaxErr(f"pos {tok.pos}: expected ';' or newline, got {tok.kind!r} ({tok.text!r})")
            name = name_tok.text
            if name in SHADOWABLE_BUILTINS:
                self.shadowed.add(name)
                name += "#global"
            defs.append((name, rhs, tuple(self.tokens[start:end])))
        start = self.i
        expr = self._parse_block_body()
        end = self.i
        self.eat("EOF")
        return Program(tuple(defs), expr, tuple(self.tokens[start:end]))

    def parse_expr(self, mode: str = "free") -> Expr:
        return self.parse_or(mode)

    def parse_or(self, mode: str = "free") -> Expr:
        left = self.parse_and(mode)
        while self._can_continue_nl(mode) and self._peek_named_global({"Or"}):
            name = self._eat_named_global()
            right = self.parse_and(mode)
            left = App(Var(name, is_global=True), Array((left, right)))
        return left

    def parse_and(self, mode: str = "free") -> Expr:
        left = self.parse_cmp(mode)
        while self._can_continue_nl(mode) and self._peek_named_global({"And"}):
            name = self._eat_named_global()
            right = self.parse_cmp(mode)
            left = App(Var(name, is_global=True), Array((left, right)))
        return left

    def parse_cmp(self, mode: str = "free") -> Expr:
        left = self.parse_add(mode)
        if self._can_continue_nl(mode) and self.peek().kind == "OP" and self.peek().text in ("==", "!="):
            sym = self.eat("OP").text
            right = self.parse_add(mode)
            res: Expr = BinOp(sym, left, right)
            if self._can_continue_nl(mode) and (
                (self.peek().kind == "OP" and self.peek().text in ("==", "!="))
                or self._peek_named_global(CMP_GLOBALS)
            ):
                raise SyntaxErr(f"pos {self.peek().pos}: parenthesize chained comparisons")
            return res
        if self._can_continue_nl(mode) and self._peek_named_global(CMP_GLOBALS):
            name = self._eat_named_global()
            right = self.parse_add(mode)
            res = App(Var(name, is_global=True), Array((left, right)))
            if self._can_continue_nl(mode) and (
                (self.peek().kind == "OP" and self.peek().text in ("==", "!="))
                or self._peek_named_global(CMP_GLOBALS)
            ):
                raise SyntaxErr(f"pos {self.peek().pos}: parenthesize chained comparisons")
            return res
        return left

    def parse_add(self, mode: str = "free") -> Expr:
        left = self.parse_mul(mode)
        while self._can_continue_nl(mode) and self.peek().kind == "OP" and self.peek().text in ("+", "-"):
            sym = self.eat("OP").text
            right = self.parse_mul(mode)
            left = BinOp(sym, left, right)
        return left

    def parse_mul(self, mode: str = "free") -> Expr:
        left = self.parse_infix_gen(mode)
        while self._can_continue_nl(mode) and self.peek().kind == "OP" and self.peek().text in ("*", "/"):
            sym = self.eat("OP").text
            right = self.parse_infix_gen(mode)
            left = BinOp(sym, left, right)
        return left

    def parse_infix_gen(self, mode: str = "free") -> Expr:
        left = self.parse_prefix(mode)
        while self._can_continue_nl(mode) and self.peek().kind == "<" and not self._peek_named_global(LOW_INFIX_GLOBALS):
            self.eat("<")
            op_expr = self.parse_expr("free")
            self.eat(">")
            right = self.parse_prefix(mode)
            left = App(op_expr, Array((left, right)))
        return left

    def parse_prefix(self, mode: str = "free") -> Expr:
        """Parse <f> <g> x as <f> (<g> x), leaving infix operators to the caller."""
        if self.peek().kind == "<":
            self.eat("<")
            fn = self.parse_expr("free")
            self.eat(">")
            return App(fn, self.parse_prefix(mode))
        if self.peek().kind == "OP" and self.peek().text == "-":
            self.eat("OP")
            return UnaryOp("-", self.parse_prefix(mode))
        return self.parse_atom()

    def _parse_paren_expr(self) -> Expr:
        self.eat("(")
        res = self._parse_block_body()
        self.eat(")")
        return res

    def _parse_if_expr(self) -> Expr:
        self.eat("LOWER")  # "if"
        cond = self.parse_expr("free")
        then_expr = self._parse_paren_expr()
        if not (self.peek().kind == "LOWER" and self.peek().text == "else"):
            tok = self.peek()
            raise SyntaxErr(f"pos {tok.pos}: expected 'else', got {tok.kind!r} ({tok.text!r})")
        self.eat("LOWER")
        if self._is_if_expr_start():
            else_expr = self._parse_if_expr()
        else:
            else_expr = self._parse_paren_expr()
        return App(Var("If", is_global=True), Array((cond, then_expr, else_expr)))

    def parse_atom(self) -> Expr:
        tok = self.peek()
        if tok.kind == "LOWER":
            if tok.text == "if" and self._is_if_expr_start():
                return self._parse_if_expr()
            self.i += 1
            return Var(tok.text, pos=tok.pos)
        if tok.kind == "STRAT":
            self.i += 1
            return Var(tok.text, is_strat=True, pos=tok.pos)
        if tok.kind == "UPPER":
            self.i += 1
            name = tok.text + "#global" if tok.text in self.shadowed else tok.text
            return Var(name, is_global=True, pos=tok.pos)
        if tok.kind in ("STRING", "NUM"):
            self.i += 1
            return Lit(self.json_literal(tok))
        if tok.kind == "BOOL":
            self.i += 1
            return Lit(tok.text == "true")
        if tok.kind == "NULL":
            self.i += 1
            return Lit(None)
        if tok.kind == "(":
            return self._parse_paren_expr()
        if tok.kind == "[":
            return self.parse_array()
        if tok.kind == "{":
            return self.parse_brace()
        raise SyntaxErr(f"pos {tok.pos}: unexpected token {tok.kind!r} ({tok.text!r})")

    def _skip_balanced(self, idx: int) -> int | None:
        if idx >= len(self.tokens) - 1 or self.tokens[idx].kind != "(":
            return None
        stk = [")"]
        j = idx + 1
        close_for = {"(": ")", "[": "]", "{": "}", "<": ">"}
        closers = {")", "]", "}", ">"}
        while j < len(self.tokens) - 1:
            tk = self.tokens[j].kind
            if tk in close_for:
                stk.append(close_for[tk])
            elif tk in closers:
                if tk != stk[-1]:
                    return None
                stk.pop()
                if not stk:
                    return j + 1
            j += 1
        return None

    def _scan_cond_and_then(self, idx: int) -> int | None:
        stk: list[str] = []
        prev_ended = False
        close_for = {"(": ")", "[": "]", "{": "}", "<": ">"}
        closers = {")", "]", "}", ">"}
        j = idx
        end = len(self.tokens) - 1  # exclude EOF
        while j < end:
            tok = self.tokens[j]
            t = tok.text
            k = tok.kind
            if stk:
                if k in close_for:
                    stk.append(close_for[k])
                elif k in closers:
                    if k != stk[-1]:
                        return None
                    stk.pop()
                    if not stk:
                        prev_ended = k != ">"
                j += 1
                continue
            if prev_ended and k == "(":
                return self._skip_balanced(j)
            if k in (";", ",", ":", "=", ")", "]", "}", ">") or (k == "LOWER" and t == "else"):
                return None
            if not prev_ended and k == "LOWER" and t == "if":
                inner = self._scan_if_chain_at(j)
                if inner is None or not inner[0]:
                    return None
                prev_ended = True
                j = inner[1]
                continue
            if k in close_for:
                stk.append(close_for[k])
                prev_ended = False
                j += 1
                continue
            if k == "OP":
                prev_ended = False
                j += 1
                continue
            prev_ended = True
            j += 1
        return None

    def _scan_if_chain_at(self, idx: int) -> tuple[bool, int] | None:
        end = len(self.tokens) - 1
        if idx + 1 >= end:
            return None
        t0, t1 = self.tokens[idx], self.tokens[idx + 1]
        if not (t0.kind == "LOWER" and t0.text == "if"):
            return None
        if not (t1.kind in EXPR_START_KINDS or (t1.kind == "OP" and t1.text == "-")):
            return None
        after_then = self._scan_cond_and_then(idx + 1)
        if after_then is None:
            return None
        if after_then < end and self.tokens[after_then].kind == "LOWER" and self.tokens[after_then].text == "else":
            if after_then + 1 < end:
                nxt = self.tokens[after_then + 1]
                if nxt.kind == "LOWER" and nxt.text == "if":
                    sub = self._scan_if_chain_at(after_then + 1)
                    if sub is not None:
                        return sub
                    return (False, after_then)
                if nxt.kind == "(":
                    after_else = self._skip_balanced(after_then + 1)
                    if after_else is not None:
                        return (True, after_else)
                    return (False, after_then)
        return (False, after_then)

    def _is_if_expr_start(self, offset: int = 0) -> bool:
        return self._scan_if_chain_at(self.i + offset) is not None

    def _pattern_end_at(self, idx: int, end: int) -> int | None:
        if idx >= end:
            return None
        if self.tokens[idx].kind == "[":
            depth = 0
            j = idx
            while j < end and self.tokens[j].kind in ("[", "]", ",", "LOWER", "STRAT"):
                tk = self.tokens[j].kind
                j += 1
                depth += (tk == "[") - (tk == "]")
                if not depth:
                    return j
            return None
        if self.tokens[idx].kind in ("LOWER", "STRAT"):
            return idx + 1
        return None

    def _binding_start_at(self, idx: int, end: int | None = None) -> bool:
        lim = (len(self.tokens) - 1) if end is None else end
        pe = self._pattern_end_at(idx, lim)
        if pe is None or pe >= lim:
            return False
        if self.tokens[pe].kind == "=":
            return True
        return self.tokens[pe].kind == ":" and pe + 1 < lim and self.tokens[pe + 1].kind == "="

    def _colon_start_at(self, idx: int) -> bool:
        end = len(self.tokens) - 1
        if idx >= end or self.tokens[idx].kind != ":":
            return False
        return not (idx + 1 < end and self.tokens[idx + 1].kind == "=")

    def _lambda_start_at(self, idx: int) -> bool:
        end = len(self.tokens) - 1
        pe = self._pattern_end_at(idx, end)
        return pe is not None and self._colon_start_at(pe)

    def _is_if_step_start(self) -> bool:
        res = self._scan_if_chain_at(self.i)
        if res is None:
            return False
        has_else, after = res
        if not has_else:
            return True
        tok = self.tokens[after]
        if tok.kind == ";":
            return True
        return (tok.nl and tok.kind not in ("EOF", ")", "}", ",", "]", ">")
                and (tok.kind != "OP" or tok.text == "-"))

    def starts_step(self, *, body: bool) -> bool:
        # Contextual syntax. A grouped array or a local called "for" or "if" is
        # still an ordinary expression. Look past a possible tuple pattern.
        if self.peek().kind == "LOWER" and self.peek().text == "for" and self.peek(1).kind in ("LOWER", "STRAT", "["):
            return True
        if self._is_if_expr_start() if body else self._is_if_step_start():
            return True
        return self._binding_start_at(self.i)

    def _parse_if_step(self, block: _Block) -> None:
        self.eat("LOWER")  # "if"
        cond = self.parse_expr("free")
        self.eat("(")
        then_block = self.parse_steps(body=True)
        self.eat(")")
        else_block: _Block | None = None
        if self.peek().kind == "LOWER" and self.peek().text == "else":
            self.eat("LOWER")
            if self._is_if_expr_start():
                else_block = _Block()
                self._parse_if_step(else_block)
            else:
                self.eat("(")
                else_block = self.parse_steps(body=True)
                self.eat(")")
        block.branch(cond, then_block, else_block, self.budget)

    def parse_steps(self, *, body: bool) -> _Block:
        block = _Block()
        while self.starts_step(body=body):
            if self.peek().kind == "LOWER" and self.peek().text == "for" and self.peek(1).kind in ("LOWER", "STRAT", "["):
                self.eat("LOWER")
                item = self.parse_pattern()
                if self.peek().text != "in":
                    raise SyntaxErr(f"pos {self.peek().pos}: expected 'in' after loop pattern")
                self.eat("LOWER")
                items = self.parse_expr("free")
                self.eat("(")
                inner = self.parse_steps(body=True)
                self.eat(")")
                block.loop(item, items, inner, self.budget)
            elif self._is_if_expr_start() if body else self._is_if_step_start():
                self._parse_if_step(block)
            else:
                pat = self.parse_pattern()
                if self.peek().kind == ":":
                    self.eat(":")
                    self.eat("=")
                    update = False
                else:
                    self.eat("=")
                    update = True
                block.bind(pat, self.parse_expr("stmt"), update)
                if self.budget:
                    self.budget.alloc(2)
            if self.peek().kind == ";":
                self.eat(";")
            elif body and self.peek().kind == ")":
                break
            elif self.peek().nl:
                self.implicit_semi_lines.append(self.tokens[self.i - 1].line)
            else:
                tok = self.peek()
                raise SyntaxErr(f"pos {tok.pos}: expected ';' or newline between steps, got {tok.kind!r} ({tok.text!r})")
        if body and self.peek().kind != ")":
            raise SyntaxErr(f"pos {self.peek().pos}: expected local binding or update in block body")
        return block

    def parse_array(self) -> Array:
        self.eat("[")
        items: list[Expr] = []
        if self.peek().kind != "]":
            items.append(self.parse_expr("free"))
            while self.peek().kind == ",":
                self.eat(",")
                items.append(self.parse_expr("free"))
        self.eat("]")
        return Array(tuple(items))

    def parse_brace(self) -> Expr:
        self.eat("{")
        nxt = self.peek().kind
        if nxt == "}":
            self.eat("}")
            return Obj(())
        if not self._colon_start_at(self.i + 1) and not self._lambda_start_at(self.i):
            # A field lowers the level. Its wrapper is projected only after
            # the low binder has validated the runtime value. The empty name
            # is impossible in source, and the binder never scopes over e.
            e = self._parse_block_body()
            self.eat("}")
            if self.budget:
                self.budget.alloc(7)
            return App(Lam(PVar(""), App(Var(""), Lit(""))), Obj((("", e),)))
        if nxt == "STRING":
            pairs: list[tuple[str, Expr]] = []
            fallback: tuple[Pat, Expr] | None = None
            while True:
                if self.peek().kind == "STRING":
                    k = self.json_literal(self.eat("STRING"))
                    self.eat(":")
                    v = self.parse_expr("free")
                    pairs.append((k, v))
                    if self.peek().kind == ",":
                        self.eat(",")
                    else:
                        break
                elif self.peek().kind in ("LOWER", "STRAT", "["):
                    fb_pat = self.parse_pattern()
                    self.eat(":")
                    fb_body = self._parse_block_body()
                    fallback = (fb_pat, fb_body)
                    break
                else:
                    tok = self.peek()
                    raise SyntaxErr(f"pos {tok.pos}: expected key or fallback pattern, got {tok.kind!r}")
            self.eat("}")
            return Obj(tuple(pairs), fallback)
        pat = self.parse_pattern()
        self.eat(":")
        body = self._parse_block_body()
        self.eat("}")
        return Lam(pat, body)

    def parse_pattern(self) -> Pat:
        tok = self.peek()
        if tok.kind == "LOWER":
            self.i += 1
            return PVar(tok.text, is_strat=False, pos=tok.pos)
        if tok.kind == "STRAT":
            self.i += 1
            return PVar(tok.text, is_strat=True, pos=tok.pos)
        if tok.kind == "[":
            self.eat("[")
            pats = [self.parse_pattern()]
            while self.peek().kind == ",":
                self.eat(",")
                pats.append(self.parse_pattern())
            self.eat("]")
            return PTuple(tuple(pats))
        raise SyntaxErr(f"pos {tok.pos}: expected pattern, got {tok.kind!r}")


# =============================================================================
# 5. Single-pass stratification on the desugared tree (depth = -level)
# =============================================================================

def check_stratified(
    tokens: tuple[Token, ...] | list[Token], globals_env: dict[str, Expr] | None = None
) -> None:
    """Check a single expression supplied as tokens, with or without a final EOF."""
    ts = list(tokens)
    if not ts or ts[-1].kind != "EOF":
        end = ts[-1].pos + len(ts[-1].text) if ts else 0
        ts.append(Token("EOF", "", end))
    parser = Parser(ts)
    expr = parser._parse_block_body()
    parser.eat("EOF")
    _check_root(expr, globals_env)


def _is_flatten(expr: Expr, env: dict[str, Expr] | None) -> TypeGuard[App]:
    # The parser renames a source definition to Flatten#global. A caller of
    # run() can also supply an ordinary global under the original spelling.
    return (isinstance(expr, App) and expr.fn == Var("Flatten", is_global=True)
            and not (env and "Flatten" in env))


def _check_root(expr: Expr, globals_env: dict[str, Expr] | None) -> None:
    # Peel at most one outer call. The argument stays at the root level.
    _check_levels(expr.arg if _is_flatten(expr, globals_env) else expr, globals_env)


def _check_levels(expr: Expr, globals_env: dict[str, Expr] | None = None) -> None:
    # Per-name stacks give expected constant-time lookup even with shadowing.
    bindings: dict[str, list[int | None]] = {}

    def bind(pat: Pat, depth: int, names: set[str]) -> None:
        if isinstance(pat, PTuple):
            for part in pat.pats:
                bind(part, depth, names)
            return
        if pat.name in names:
            raise StratErr(f"pos {pat.pos}: duplicate binder '{pat.name}'")
        names.add(pat.name)
        bindings.setdefault(pat.name, []).append(depth if pat.is_strat else None)

    def clause(pat: Pat, body: Expr, depth: int) -> None:
        names: set[str] = set()
        bind(pat, depth, names)
        visit(body, depth)
        for name in names:
            bindings[name].pop()

    def visit(e: Expr, depth: int) -> None:
        if isinstance(e, Var):
            if e.is_global:
                if e.name == "Flatten" and not (globals_env and e.name in globals_env):
                    raise StratErr(f"pos {e.pos}: {FLATTEN_PLACEMENT}")
                if globals_env is not None and e.name not in BUILTINS and e.name not in globals_env:
                    raise StratErr(f"pos {e.pos}: undefined or forward global '{e.name}'")
                return
            if not bindings.get(e.name):
                raise StratErr(f"pos {e.pos}: unbound local '{e.name}'")
            bound = bindings[e.name][-1]
            if bound is not None and bound != depth:
                raise StratErr(
                    f"pos {e.pos}: stratification clash on '{e.name}' "
                    f"(bound at {bound}, used at {depth})"
                )
        elif isinstance(e, App):
            visit(e.fn, depth - 1)
            visit(e.arg, depth)
        elif isinstance(e, Lam):
            clause(e.pat, e.body, depth + 1)
        elif isinstance(e, Obj):
            for _, value in e.pairs:
                visit(value, depth + 1)
            if e.fallback is not None:
                clause(*e.fallback, depth + 1)
        elif isinstance(e, Array):
            for item in e.items:
                visit(item, depth)
        elif isinstance(e, UnaryOp):
            visit(e.operand, depth)
        elif isinstance(e, BinOp):
            visit(e.left, depth)
            visit(e.right, depth)
        elif not isinstance(e, Lit):
            raise TypeError(e)

    visit(expr, 0)


# =============================================================================
# 6. Static one-bit check for finitary values
# =============================================================================

def is_pure_json(e: Expr) -> bool:
    if isinstance(e, Lit):
        return True
    if isinstance(e, Array):
        return all(is_pure_json(x) for x in e.items)
    if isinstance(e, Obj):
        return e.fallback is None and all(is_pure_json(v) for _, v in e.pairs)
    return False


def pat_has_plain(p: Pat) -> bool:
    if isinstance(p, PVar):
        return not p.is_strat
    return any(pat_has_plain(sub) for sub in p.pats)


class _PurityChecker:
    """Cache one bit per syntax node for the lifetime of a checked program."""

    def __init__(self, definitions: dict[str, Expr]):
        self.definitions = definitions
        self.pure: dict[int, bool] = {}

    def resolve(self, e: Expr) -> Expr:
        """Follow aliases to earlier definitions, without evaluating them."""
        seen: set[str] = set()
        while isinstance(e, Var) and e.is_global and e.name in self.definitions:
            if e.name in seen:
                raise StratErr(f"cyclic definition '{e.name}'")
            seen.add(e.name)
            e = self.definitions[e.name]
        return e

    def check_arg(self, pat: Pat, arg: Expr) -> None:
        if isinstance(pat, PVar) and pat.name == "":
            return  # Generated by {e}. bind_pat enforces the data check.
        if isinstance(pat, PTuple) and isinstance(arg, Array) and len(pat.pats) == len(arg.items):
            for sub_p, sub_a in zip(pat.pats, arg.items):
                self.check_arg(sub_p, sub_a)
        elif pat_has_plain(pat) and not self.infer(arg):
            raise PurityErr(
                f"static purity violation: plain binder in '{fmt_pat(pat)}' "
                f"requires statically pure JSON, got {fmt(arg)}"
            )

    def infer(self, e: Expr) -> bool:
        key = id(e)
        if key not in self.pure:
            self.pure[key] = self._infer(e)
        return self.pure[key]

    def _infer(self, e: Expr) -> bool:
        if isinstance(e, Lit):
            return True
        if isinstance(e, Var):
            if not e.is_global:
                return not e.is_strat
            target = self.resolve(e)
            return target is not e and self.infer(target)
        if isinstance(e, UnaryOp):
            self.infer(e.operand)
            return True
        if isinstance(e, BinOp):
            self.infer(e.left)
            self.infer(e.right)
            return True
        # Visit every child, even after finding a non-finitary sibling. An unchecked
        # sibling can itself contain an invalid call, including in a dead branch.
        if isinstance(e, Array):
            pure = True
            for item in e.items:
                pure &= self.infer(item)
            return pure
        if isinstance(e, Obj):
            pure = True
            for _, value in e.pairs:
                pure &= self.infer(value)
            if e.fallback is not None:
                self.infer(e.fallback[1])
                return False
            return pure
        if isinstance(e, Lam):
            self.infer(e.body)
            return False
        if isinstance(e, App):
            fn_pure = self.infer(e.fn)
            arg_pure = self.infer(e.arg)
            fn = self.resolve(e.fn)
            if isinstance(fn, Var) and fn.is_global:
                if fn.name == "If" and isinstance(e.arg, Array) and len(e.arg.items) == 3:
                    return self.infer(e.arg.items[1]) and self.infer(e.arg.items[2])
                if fn.name in {"And", "Or", "Not"} | CMP_GLOBALS:
                    return True
                if fn.name == "Fold":
                    return False
                if fn.name in {"Merge", "If", "Flatten"}:
                    return arg_pure
            if isinstance(fn, App):
                op = self.resolve(fn.fn)
                if isinstance(op, Var) and op.is_global and op.name == "Fold":
                    step = self.resolve(fn.arg)
                    clean = self.call(step, e.arg, self.infer(fn.arg), mapped=False)
                    return arg_pure and clean
                if isinstance(op, Var) and op.is_global and op.name == "Filter":
                    self.call(self.resolve(fn.arg), e.arg, self.infer(fn.arg), mapped=True)
                    return arg_pure  # Selected elements come from the input.
                if isinstance(op, Var) and op.is_global and op.name == "Map":
                    return self.call(self.resolve(fn.arg), e.arg, self.infer(fn.arg), mapped=True)
            return self.call(fn, e.arg, fn_pure, mapped=False)
        raise TypeError(e)

    def call(self, fn: Expr, arg: Expr, fn_pure: bool, *, mapped: bool) -> bool:
        # Successful calls return data even if the argument contains functions.
        # This also covers aliases and use as a Map callback.
        if isinstance(fn, Var) and fn.is_global and fn.name in {"Keys", "Join"}:
            return True
        if isinstance(fn, Lam):
            pat = fn.pat
        elif isinstance(fn, Obj) and fn.fallback is not None:
            pat = fn.fallback[0]
        else:
            pat = None

        if pat is not None:
            if mapped and isinstance(arg, Array):
                for item in arg.items:
                    self.check_arg(pat, item)
            else:
                self.check_arg(pat, arg)

        if isinstance(fn, Lam):
            return self.infer(fn.body)
        if isinstance(fn, Obj):
            if not mapped and isinstance(arg, Lit) and isinstance(arg.val, str):
                table = dict(fn.pairs)
                if arg.val in table:
                    return self.infer(table[arg.val])
                return fn.fallback is None or self.infer(fn.fallback[1])
            return all(self.infer(v) for _, v in fn.pairs) and (
                fn.fallback is None or self.infer(fn.fallback[1])
            )
        return fn_pure


def check_purity(ast: Expr, globals_env: dict[str, Expr] | None = None) -> bool:
    return _PurityChecker(globals_env or {}).infer(ast)


# =============================================================================
# 7. Budgeted substitution, runtime checks for finitary values, deep merge and evaluation
# =============================================================================

def pat_vars(p: Pat) -> set[str]:
    if isinstance(p, PVar):
        return {p.name}
    out: set[str] = set()
    for sub in p.pats:
        out |= pat_vars(sub)
    return out


def rename_pat(p: Pat, renames: dict[str, str]) -> Pat:
    if isinstance(p, PVar):
        return PVar(renames.get(p.name, p.name), is_strat=p.is_strat)
    return PTuple(tuple(rename_pat(sub, renames) for sub in p.pats))


def free_vars(e: Expr) -> set[str]:
    if isinstance(e, Var):
        return set() if e.is_global else {e.name}
    if isinstance(e, Lit):
        return set()
    if isinstance(e, UnaryOp):
        return free_vars(e.operand)
    if isinstance(e, BinOp):
        return free_vars(e.left) | free_vars(e.right)
    if isinstance(e, Array):
        return set().union(*(free_vars(x) for x in e.items))
    if isinstance(e, Obj):
        fvs = set().union(*(free_vars(v) for _, v in e.pairs)) if e.pairs else set()
        if e.fallback is not None:
            fb_pat, fb_body = e.fallback
            fvs |= free_vars(fb_body) - pat_vars(fb_pat)
        return fvs
    if isinstance(e, Lam):
        return free_vars(e.body) - pat_vars(e.pat)
    if isinstance(e, App):
        return free_vars(e.fn) | free_vars(e.arg)
    raise TypeError(e)


def _is_partial_map(e: Expr) -> TypeGuard[App]:
    return isinstance(e, App) and isinstance(e.fn, Var) and e.fn.is_global and e.fn.name == "Map"


def _is_partial_filter(e: Expr) -> TypeGuard[App]:
    return isinstance(e, App) and isinstance(e.fn, Var) and e.fn.is_global and e.fn.name == "Filter"


def _is_partial_fold(e: Expr) -> TypeGuard[App]:
    return isinstance(e, App) and isinstance(e.fn, Var) and e.fn.is_global and e.fn.name == "Fold"


def _is_callable(e: Expr) -> bool:
    return (
        isinstance(e, (Obj, Lam))
        or (isinstance(e, Var) and e.is_global and e.name in BUILTINS)
        or _is_partial_map(e) or _is_partial_fold(e) or _is_partial_filter(e)
    )


def is_value(e: Expr) -> bool:
    return isinstance(e, (Lit, Array)) or _is_callable(e)


def check_output_size(e: Expr, limit: int) -> int:
    total = 0
    stack: list[Expr] = [e]
    while stack:
        cur = stack.pop()
        total += 1
        if total > limit:
            raise BudgetErr(f"output size budget exceeded ({limit} nodes)")
        if isinstance(cur, UnaryOp):
            stack.append(cur.operand)
        elif isinstance(cur, BinOp):
            stack.append(cur.left)
            stack.append(cur.right)
        elif isinstance(cur, Array):
            stack.extend(cur.items)
        elif isinstance(cur, Obj):
            for _, v in cur.pairs:
                stack.append(v)
            if cur.fallback is not None:
                stack.append(cur.fallback[1])
        elif isinstance(cur, Lam):
            stack.append(cur.body)
        elif isinstance(cur, App):
            stack.append(cur.fn)
            stack.append(cur.arg)
    return total


def deep_merge(base: Obj, override: Obj, budget: Budget | None = None) -> Obj:
    merged: dict[str, Expr] = dict(base.pairs)
    if budget is not None:
        budget.alloc(len(base.pairs) + 1)
    for k, v_over in override.pairs:
        if budget is not None:
            budget.alloc(1)
        v_base = merged.get(k)
        if (
            isinstance(v_base, Obj)
            and isinstance(v_over, Obj)
            and v_base.fallback is None
            and v_over.fallback is None
        ):
            merged[k] = deep_merge(v_base, v_over, budget)
        else:
            merged[k] = v_over
    fb = override.fallback if override.fallback is not None else base.fallback
    return Obj(tuple(merged.items()), fb)


def fresh_name(base: str, avoid: set[str]) -> str:
    n = 1
    while f"{base}_{n}" in avoid:
        n += 1
    return f"{base}_{n}"


def _subst_binder(
    pat: Pat, body: Expr, env: dict[str, Expr], budget: Budget | None
) -> tuple[Pat, Expr]:
    bound = pat_vars(pat)
    inner_env = {k: v for k, v in env.items() if k not in bound}
    if not inner_env:
        return pat, body
    fv_rhs = set().union(*(free_vars(v) for v in inner_env.values()))
    clashes = bound & fv_rhs
    if clashes:
        avoid = fv_rhs | free_vars(body) | bound
        renames: dict[str, str] = {}
        for name in clashes:
            new = fresh_name(name, avoid)
            avoid.add(new)
            renames[name] = new
        new_pat = rename_pat(pat, renames)
        new_body = subst(
            body,
            {k: Var(v, is_strat=k.startswith("$")) for k, v in renames.items()},
            budget,
        )
        return new_pat, subst(new_body, inner_env, budget)
    return pat, subst(body, inner_env, budget)


def subst(e: Expr, env: dict[str, Expr], budget: Budget | None = None) -> Expr:
    if not env:
        return e
    if budget is not None:
        budget.alloc(1)
    if isinstance(e, Var):
        return env.get(e.name, e) if not e.is_global else e
    if isinstance(e, Lit):
        return e
    if isinstance(e, UnaryOp):
        return UnaryOp(e.op, subst(e.operand, env, budget))
    if isinstance(e, BinOp):
        return BinOp(e.op, subst(e.left, env, budget), subst(e.right, env, budget))
    if isinstance(e, Array):
        return Array(tuple(subst(x, env, budget) for x in e.items))
    if isinstance(e, Obj):
        new_pairs = tuple((k, subst(v, env, budget)) for k, v in e.pairs)
        new_fb = (
            _subst_binder(e.fallback[0], e.fallback[1], env, budget)
            if e.fallback is not None
            else None
        )
        return Obj(new_pairs, new_fb)
    if isinstance(e, App):
        return App(subst(e.fn, env, budget), subst(e.arg, env, budget))
    if isinstance(e, Lam):
        new_pat, new_body = _subst_binder(e.pat, e.body, env, budget)
        return Lam(new_pat, new_body)
    raise TypeError(e)


def match_pat(p: Pat, arg: Expr) -> dict[str, tuple[bool, Expr]] | None:
    if isinstance(p, PVar):
        return {p.name: (p.is_strat, arg)}
    if isinstance(p, PTuple) and isinstance(arg, Array) and len(p.pats) == len(arg.items):
        out: dict[str, tuple[bool, Expr]] = {}
        for sub_p, sub_a in zip(p.pats, arg.items):
            sub_m = match_pat(sub_p, sub_a)
            if sub_m is None:
                return None
            out.update(sub_m)
        return out
    return None


def bind_pat(p: Pat, arg: Expr) -> dict[str, Expr] | None:
    matched = match_pat(p, arg)
    if matched is None:
        return None
    bindings: dict[str, Expr] = {}
    for name, (is_strat, val) in matched.items():
        if not is_strat and not is_pure_json(val):
            if not free_vars(val):
                if name == "":
                    raise EvalErr("{e} requires a finitary JSON result")
                raise EvalErr(
                    f"purity violation: plain binder '{name}' requires pure JSON "
                    f"(use '${name}' for closures), got {fmt(val)}"
                )
            return None
        bindings[name] = val
    return bindings


def is_num(v: Any) -> bool:
    return isinstance(v, (int, float)) and not isinstance(v, bool)


def _equal_values(a: Expr, b: Expr) -> bool:
    """Compare evaluated data without changing syntax equality or display order."""
    if isinstance(a, Obj) and isinstance(b, Obj):
        # Lookup also uses the last occurrence of each key.
        left, right = dict(a.pairs), dict(b.pairs)
        return (
            a.fallback == b.fallback
            and left.keys() == right.keys()
            and all(_equal_values(value, right[key]) for key, value in left.items())
        )
    if isinstance(a, Array) and isinstance(b, Array):
        return len(a.items) == len(b.items) and all(
            _equal_values(x, y) for x, y in zip(a.items, b.items)
        )
    # Literal equality is type-sensitive. Function bodies remain unevaluated.
    return a == b


def eval_eq(a: Expr, b: Expr) -> bool | None:
    if isinstance(a, Lit) and isinstance(b, Lit):
        return a == b
    if not free_vars(a) and not free_vars(b):
        return _equal_values(a, b)
    return None


def _stuck_call(fn: Expr, arg: Expr, reason: str) -> App:
    """Only open terms can still acquire an argument or callee via substitution."""
    if free_vars(fn) or free_vars(arg):
        return App(fn, arg)
    raise EvalErr(f"{reason}: {fmt(App(fn, arg))}")


def eval_expr(
    e: Expr,
    globals_env: dict[str, Expr] | None = None,
    budget: Budget | None = None,
    _depth: int = 0,
) -> Expr:
    if budget is not None:
        budget.tick()
        if _depth > budget.max_eval_depth:
            raise BudgetErr(f"evaluation recursion depth exceeded ({budget.max_eval_depth})")

    genv = globals_env or {}
    if isinstance(e, Var):
        if e.is_global and e.name in genv:
            return eval_expr(genv[e.name], genv, budget, _depth + 1)
        return e
    if isinstance(e, Lit):
        return e
    if isinstance(e, UnaryOp):
        v = eval_expr(e.operand, genv, budget, _depth + 1)
        if e.op == "-":
            if isinstance(v, Lit) and is_num(v.val):
                res = -v.val
                if budget is not None:
                    budget.check_int(res)
                return Lit(res)
            if is_value(v):
                raise EvalErr(f"unary '-' requires a number, got {fmt(v)}")
        return UnaryOp(e.op, v)
    if isinstance(e, BinOp):
        a = eval_expr(e.left, genv, budget, _depth + 1)
        b = eval_expr(e.right, genv, budget, _depth + 1)
        if e.op == "==":
            eq = eval_eq(a, b)
            if eq is not None:
                return Lit(eq)
        elif e.op == "!=":
            eq = eval_eq(a, b)
            if eq is not None:
                return Lit(not eq)
        elif e.op in ("+", "-", "*", "/"):
            if isinstance(a, Lit) and isinstance(b, Lit) and is_num(a.val) and is_num(b.val):
                if e.op == "+":
                    res = a.val + b.val
                elif e.op == "-":
                    res = a.val - b.val
                elif e.op == "*":
                    res = a.val * b.val
                else:
                    if b.val == 0:
                        raise EvalErr("division by zero")
                    res = a.val / b.val
                if isinstance(res, float) and not math.isfinite(res):
                    raise EvalErr("arithmetic result out of range")
                if budget is not None:
                    budget.check_int(res)
                return Lit(res)
            if is_value(a) and is_value(b):
                raise EvalErr(f"operator '{e.op}' requires numbers, got {fmt(a)} and {fmt(b)}")
        return BinOp(e.op, a, b)
    if isinstance(e, Array):
        if budget is not None:
            budget.alloc(len(e.items) + 1)
        return Array(tuple(eval_expr(x, genv, budget, _depth + 1) for x in e.items))
    if isinstance(e, Obj):
        if budget is not None:
            budget.alloc(len(e.pairs) + 1)
        new_pairs = tuple((k, eval_expr(v, genv, budget, _depth + 1)) for k, v in e.pairs)
        return Obj(new_pairs, e.fallback)
    if isinstance(e, Lam):
        # Defer bodies until application, just as for object fallbacks.
        return e
    if isinstance(e, App):
        fn = eval_expr(e.fn, genv, budget, _depth + 1)

        # Keep literal branches unevaluated. A computed argument may also
        # produce an array, in which case its elements are already values.
        lazy = (
            isinstance(fn, Var) and fn.is_global and fn.name in {"If", "And", "Or"}
            and isinstance(e.arg, Array)
        )
        arg = e.arg if lazy else eval_expr(e.arg, genv, budget, _depth + 1)

        if (
            isinstance(fn, Var)
            and fn.is_global
            and fn.name == "If"
            and isinstance(arg, Array)
            and len(arg.items) == 3
        ):
            cond = eval_expr(arg.items[0], genv, budget, _depth + 1)
            if isinstance(cond, Lit) and isinstance(cond.val, bool):
                branch = arg.items[1] if cond.val else arg.items[2]
                return eval_expr(branch, genv, budget, _depth + 1)
            if is_value(cond):
                raise EvalErr(f"If condition must be a boolean, got {fmt(cond)}")
            return App(fn, Array((cond, arg.items[1], arg.items[2])))

        if (
            isinstance(fn, Var)
            and fn.is_global
            and fn.name in ("And", "Or")
            and isinstance(arg, Array)
            and len(arg.items) == 2
        ):
            left = eval_expr(arg.items[0], genv, budget, _depth + 1)
            if isinstance(left, Lit) and isinstance(left.val, bool):
                if fn.name == "And" and not left.val:
                    return Lit(False)
                if fn.name == "Or" and left.val:
                    return Lit(True)
                right = eval_expr(arg.items[1], genv, budget, _depth + 1)
                if isinstance(right, Lit) and isinstance(right.val, bool):
                    return right
                if is_value(right):
                    raise EvalErr(f"{fn.name} requires boolean operands, got {fmt(right)}")
                return App(fn, Array((left, right)))
            if is_value(left):
                raise EvalErr(f"{fn.name} requires boolean operands, got {fmt(left)}")
            return App(fn, Array((left, arg.items[1])))

        if isinstance(fn, Lam):
            bindings = bind_pat(fn.pat, arg)
            if bindings is not None:
                return eval_expr(subst(fn.body, bindings, budget), genv, budget, _depth + 1)
            return _stuck_call(fn, arg, "argument does not match parameter pattern")

        if isinstance(fn, Var) and fn.is_global and fn.name == "Keys":
            if not isinstance(arg, Obj):
                return _stuck_call(fn, arg, "Keys expects an object")
            if budget is not None:
                budget.tick(len(arg.pairs))
                budget.alloc()
            keys: dict[str, Lit] = {}
            for key, _ in arg.pairs:
                if key not in keys:
                    if budget is not None:
                        budget.alloc()
                        budget.charge_string(key)
                    keys[key] = Lit(key)
            return Array(tuple(keys.values()))

        if isinstance(fn, Var) and fn.is_global and fn.name == "Join":
            if not (isinstance(arg, Array) and len(arg.items) == 2
                    and isinstance(arg.items[0], Lit) and isinstance(arg.items[0].val, str)
                    and isinstance(arg.items[1], Array)):
                return _stuck_call(fn, arg, "Join expects [string separator, array of strings]")
            sep, items = arg.items
            if budget is not None:
                budget.tick(len(items.items))
                budget.alloc()
                budget.charge_string(sep.val, len(items.items) - 1)
            parts: list[str] = []
            for item in items.items:
                if not (isinstance(item, Lit) and isinstance(item.val, str)):
                    return _stuck_call(fn, arg, "Join expects an array of strings")
                if budget is not None:
                    budget.charge_string(item.val)
                parts.append(item.val)
            return Lit(sep.val.join(parts))

        if isinstance(fn, Var) and fn.is_global and fn.name == "Fold":
            if _is_callable(arg):
                return App(fn, arg)
            return _stuck_call(fn, arg, "Fold requires a function or object")

        if _is_partial_fold(fn):
            if not (isinstance(arg, Array) and len(arg.items) == 2
                    and isinstance(arg.items[1], Array)):
                return _stuck_call(fn, arg, "Fold expects [seed, array]")
            acc, items = arg.items
            for item in items.items:
                if budget is not None:
                    budget.alloc(2)
                acc = eval_expr(App(fn.arg, Array((acc, item))), genv, budget, _depth + 1)
            return acc

        if isinstance(fn, Var) and fn.is_global and fn.name in ("Map", "Filter"):
            if _is_callable(arg):
                return App(fn, arg)
            return _stuck_call(fn, arg, f"{fn.name} requires a function or object")

        if _is_partial_filter(fn):
            if not isinstance(arg, Array):
                return _stuck_call(fn, arg, "Filter expects an array")
            if budget is not None:
                budget.alloc(len(arg.items) + 1)
            tests = [eval_expr(App(fn.arg, item), genv, budget, _depth + 1)
                     for item in arg.items]
            if not all(isinstance(t, Lit) and isinstance(t.val, bool) for t in tests):
                raise EvalErr("Filter predicate must return a boolean")
            return Array(tuple(item for item, t in zip(arg.items, tests) if t.val))

        if _is_partial_map(fn):
            if not isinstance(arg, Array):
                return _stuck_call(fn, arg, "Map requires an array as its second argument")
            if budget is not None:
                budget.alloc(len(arg.items) + 1)
            return Array(
                tuple(eval_expr(App(fn.arg, item), genv, budget, _depth + 1) for item in arg.items)
            )

        if isinstance(fn, Obj):
            if isinstance(arg, Lit) and isinstance(arg.val, str):
                table = dict(fn.pairs)
                if arg.val in table:
                    return table[arg.val]
            if fn.fallback is not None:
                fb_pat, fb_body = fn.fallback
                bindings = bind_pat(fb_pat, arg)
                if bindings is not None:
                    return eval_expr(subst(fb_body, bindings, budget), genv, budget, _depth + 1)
                return _stuck_call(fn, arg, "argument does not match fallback pattern")
            if isinstance(arg, Lit) and isinstance(arg.val, str):
                raise EvalErr(f"missing JSON key {arg.val!r}")
            return _stuck_call(fn, arg, "object lookup requires a string key")

        if isinstance(fn, Var) and fn.is_global and fn.name == "Not":
            if isinstance(arg, Lit) and isinstance(arg.val, bool):
                return Lit(not arg.val)
            if is_value(arg):
                raise EvalErr(f"Not requires a boolean, got {fmt(arg)}")

        if (
            isinstance(fn, Var)
            and fn.is_global
            and fn.name == "Merge"
            and isinstance(arg, Array)
            and len(arg.items) == 2
        ):
            a, b = arg.items
            if isinstance(a, Obj) and isinstance(b, Obj):
                return deep_merge(a, b, budget)
            if is_value(a) and is_value(b):
                raise EvalErr(f"Merge requires two objects, got {fmt(a)} and {fmt(b)}")

        if (
            isinstance(fn, Var)
            and fn.is_global
            and fn.name in CMP_GLOBALS
            and isinstance(arg, Array)
            and len(arg.items) == 2
        ):
            a, b = arg.items
            if isinstance(a, Lit) and isinstance(b, Lit):
                both_num = is_num(a.val) and is_num(b.val)
                both_str = isinstance(a.val, str) and isinstance(b.val, str)
                if both_num or both_str:
                    if fn.name == "LT":
                        return Lit(a.val < b.val)
                    if fn.name == "GT":
                        return Lit(a.val > b.val)
                    if fn.name == "LE":
                        return Lit(a.val <= b.val)
                    if fn.name == "GE":
                        return Lit(a.val >= b.val)

        if isinstance(fn, Var) and fn.is_global and fn.name in BUILTINS:
            return _stuck_call(fn, arg, f"invalid argument to {fn.name}")
        return _stuck_call(fn, arg, "expected a function or object")
    raise TypeError(e)


# =============================================================================
# 8. Public API & Self-Test Suite
# =============================================================================

def _same_syntax(a: Program, b: Program) -> bool:
    # Ignore source positions and implicit separators. Walk iteratively so
    # even long, flat sequences lowered to nested applications can compare.
    from dataclasses import fields, is_dataclass

    if len(a.defs) != len(b.defs):
        return False
    pending: list[tuple[Any, Any]] = [(a.expr, b.expr)]
    for (x, lhs, _), (y, rhs, _) in zip(a.defs, b.defs):
        if x != y:
            return False
        pending.append((lhs, rhs))
    while pending:
        left, right = pending.pop()
        if type(left) is not type(right):
            return False
        if isinstance(left, tuple):
            if len(left) != len(right):
                return False
            pending.extend(zip(left, right))
        elif is_dataclass(left):
            pending.extend((getattr(left, f.name), getattr(right, f.name))
                           for f in fields(left) if f.compare)
        elif left != right:
            return False
    return True


def format_nfj(src: str, *, budget: Budget | None = None) -> str:
    """Indent braced source by four spaces per open brace minus open angle brackets."""
    _check_input_size(src, budget)
    norm = src.replace("\r\n", "\n").replace("\r", "\n")
    tokens = lex(norm, max_tokens=budget.max_tokens if budget else None)
    precheck_tokens(
        tokens,
        sandbox=False,
        max_nesting=budget.max_nesting if budget else None,
    )
    parser = Parser(tokens, budget)
    original = parser.parse_program()
    # Permit unresolved names and very long flat expressions. Only the
    # position of the unshadowed root head may spell the new operation.
    for name, expr, ts in (*original.defs, ("", original.expr, original.expr_tokens)):
        head = expr.fn.pos if _is_flatten(expr, None) else None
        for tok in ts:
            if tok.kind == "UPPER" and tok.text == "Flatten" and tok.pos != head:
                raise StratErr(f"pos {tok.pos}: {FLATTEN_PLACEMENT}")
        if name == "Flatten#global":
            break
    semi_lines = set(parser.implicit_semi_lines)

    raw_items: list[tuple[str, Any, Any]] = []
    for line_idx, line in enumerate(norm.split("\n")):
        stripped = line.lstrip()
        if not stripped:
            if raw_items and raw_items[-1][0] != "blank":
                raw_items.append(("blank", None, None))
            continue
        pos = 0
        seen_code = False
        add_semi = line_idx in semi_lines
        added_semi = False
        while pos < len(line):
            m = TOKEN_SPEC.match(line, pos)
            assert m is not None
            kind = m.lastgroup
            text = m.group()
            pos = m.end()
            if kind == "WS":
                continue
            if kind == "COMMENT":
                if add_semi and seen_code and not added_semi:
                    raw_items.append(("tok", ";", None))
                    added_semi = True
                raw_items.append(("comment", text, seen_code))
                break
            raw_items.append(("tok", text, None))
            seen_code = True
        if add_semi and seen_code and not added_semi:
            raw_items.append(("tok", ";", None))
    if raw_items and raw_items[-1][0] == "blank":
        raw_items.pop()

    close_for = {"{": "}", "[": "]", "(": ")", "<": ">"}
    closers = {"}", "]", ")", ">"}
    stack: list[tuple[str, str, list[tuple[Any, ...]]]] = []
    cur: list[tuple[Any, ...]] = []
    for tag, a, b in raw_items:
        if tag == "comment":
            cur.append(("comment", a, b))
        elif tag == "blank":
            cur.append(("blank",))
        else:
            if a in close_for:
                stack.append((a, close_for[a], cur))
                cur = []
            elif a in closers and stack and stack[-1][1] == a:
                op, cl, parent = stack.pop()
                parent.append(("group", op, cl, cur))
                cur = parent
            else:
                cur.append(("atom", a))
    while stack:
        op, cl, parent = stack.pop()
        parent.append(("group", op, cl, cur))
        cur = parent
    tree = cur

    unary_preds = {"{", "(", "[", "<", ">", ",", ":", ";", "=", "+", "-", "*", "/", "==", "!=", "in"}

    def is_unary_minus(prev: str | None) -> bool:
        return prev is None or prev in unary_preds

    def needs_space(prev: str, prev_u: bool, curr: str, nxt: str | None) -> bool:
        if prev == "-" and curr.startswith("-"):
            return True
        if prev == ":" and curr == "=":
            return False
        if prev_u:
            return False
        if prev in ("{", "(", "[", "<"):
            return False
        if curr in ("}", ")", "]", ">", ",", ";"):
            return False
        if curr == ":":
            return nxt == "="
        return True

    def is_var(t: str) -> bool:
        return bool(t) and (t[0].islower() or t[0] == "_") and t not in ("true", "false", "null")

    def is_binder_tok(t: str) -> bool:
        return is_var(t) or t.startswith("$")

    def is_expr_start(t: str) -> bool:
        return (
            t in ("(", "[", "{", "<", "-", "true", "false", "null")
            or t.startswith('"')
            or (bool(t) and (t[0].isdigit() or t[0].isupper()))
            or is_var(t)
            or t.startswith("$")
        )

    def is_slot_start(prev: str | None) -> bool:
        return prev is None or prev in ("{", "(", "[", "<", ",", ":", ";", "=", "in")

    def collect_flat(ns: list[tuple[Any, ...]]) -> list[str] | None:
        out: list[str] = []
        for n in ns:
            if n[0] == "atom":
                out.append(n[1])
            elif n[0] == "comment":
                return None
            elif n[0] == "group":
                inner = collect_flat(n[3])
                if inner is None:
                    return None
                out.append(n[1])
                out.extend(inner)
                out.append(n[2])
        return out

    def has_disallowed_inline(ts: list[str]) -> bool:
        prev: str | None = None
        for i, t in enumerate(ts):
            nxt = ts[i + 1] if i + 1 < len(ts) else None
            if t == ";":
                return True
            if t == "for" and is_slot_start(prev) and nxt is not None and (nxt == "[" or is_binder_tok(nxt)):
                return True
            if t == "if" and (is_slot_start(prev) or prev == "else") and nxt is not None and is_expr_start(nxt):
                return True
            prev = t
        return False

    def join_inline(ts: list[str]) -> str:
        parts: list[str] = []
        prev: str | None = None
        prev_u = False
        for i, t in enumerate(ts):
            nxt = ts[i + 1] if i + 1 < len(ts) else None
            u = t == "-" and is_unary_minus(prev)
            if prev is not None and needs_space(prev, prev_u, t, nxt):
                parts.append(" ")
            parts.append(t)
            prev = t
            prev_u = u
        return "".join(parts)

    def inline_nodes(ns: list[tuple[Any, ...]], max_len: int = 72) -> str | None:
        ts = collect_flat(ns)
        if ts is None or has_disallowed_inline(ts):
            return None
        s = join_inline(ts)
        return s if len(s) <= max_len else None

    def is_trivia(n: tuple[Any, ...]) -> bool:
        return n[0] in ("comment", "blank")

    def first_code(ns: list[tuple[Any, ...]], start: int = 0) -> tuple[Any, ...] | None:
        for i in range(start, len(ns)):
            if not is_trivia(ns[i]):
                return ns[i]
        return None

    def split_segments(sep: str, ns: list[tuple[Any, ...]]) -> list[tuple[list[tuple[Any, ...]], bool]]:
        segs: list[tuple[list[tuple[Any, ...]], bool]] = []
        cur_seg: list[tuple[Any, ...]] = []
        i = 0
        while i < len(ns):
            n = ns[i]
            if n[0] == "atom" and n[1] == sep:
                if i + 1 < len(ns) and ns[i + 1][0] == "comment" and ns[i + 1][2]:
                    cur_seg.append(ns[i + 1])
                    i += 2
                else:
                    i += 1
                segs.append((cur_seg, True))
                cur_seg = []
            else:
                cur_seg.append(n)
                i += 1
        if cur_seg:
            segs.append((cur_seg, False))
        return segs

    def split_top_colon(ns: list[tuple[Any, ...]]) -> tuple[list[tuple[Any, ...]], list[tuple[Any, ...]]] | None:
        for i, n in enumerate(ns):
            if n[0] == "atom" and n[1] == ":":
                fc = first_code(ns, i + 1)
                if fc is not None and fc[0] == "atom" and fc[1] == "=":
                    continue
                return ns[:i], ns[i + 1 :]
        return None

    def strip_trailing_trivia(ns: list[tuple[Any, ...]]) -> tuple[list[tuple[Any, ...]], list[tuple[Any, ...]]]:
        k = len(ns)
        while k > 0 and is_trivia(ns[k - 1]):
            k -= 1
        return ns[:k], ns[k:]

    def next_atom_after(ns: list[tuple[Any, ...]], start: int = 0) -> str | None:
        for i in range(start, len(ns)):
            n = ns[i]
            if n[0] == "atom":
                return n[1]
            if n[0] == "group":
                return n[1]
        return None

    lines: list[str] = []
    cur_indent = ""
    cur_text = ""
    prev_tok: str | None = None
    prev_unary = False

    def indent(depth: int) -> str:
        # Preserve negative depths within a function head until a line is emitted.
        return " " * (4 * max(0, depth))

    def flush_line() -> None:
        nonlocal cur_indent, cur_text, prev_tok, prev_unary
        if cur_text:
            lines.append(cur_indent + cur_text)
            cur_indent = ""
            cur_text = ""
            prev_tok = None
            prev_unary = False

    def emit_blank() -> None:
        flush_line()
        if lines and lines[-1] != "":
            lines.append("")

    def emit_comment(depth: int, text: str, inline: bool) -> None:
        nonlocal cur_indent, cur_text, prev_tok, prev_unary
        if inline and cur_text:
            lines.append(cur_indent + cur_text + " " + text)
            cur_indent = ""
            cur_text = ""
            prev_tok = None
            prev_unary = False
        else:
            flush_line()
            lines.append(indent(depth) + text)

    def push_raw_token(depth: int, tok: str, nxt: str | None) -> None:
        nonlocal cur_indent, cur_text, prev_tok, prev_unary
        u = tok == "-" and is_unary_minus(prev_tok)
        if not cur_text:
            cur_indent = indent(depth)
            cur_text = tok
        else:
            sep = " " if needs_space(prev_tok or "", prev_unary, tok, nxt) else ""
            cur_text = cur_text + sep + tok
        prev_tok = tok
        prev_unary = u

    def push_inline_group(depth: int, open_tok: str, close_tok: str, rendered: str) -> None:
        nonlocal cur_indent, cur_text, prev_tok, prev_unary
        if not cur_text:
            cur_indent = indent(depth)
            cur_text = rendered
        else:
            sep = " " if needs_space(prev_tok or "", prev_unary, open_tok, None) else ""
            cur_text = cur_text + sep + rendered
        prev_tok = close_tok
        prev_unary = False

    def open_multi_line(depth: int, open_tok: str, children: list[tuple[Any, ...]]) -> list[tuple[Any, ...]]:
        push_raw_token(depth, open_tok, None)
        if children and children[0][0] == "comment" and children[0][2]:
            emit_comment(depth, children[0][1], True)
            return children[1:]
        flush_line()
        return children

    def emit_group_multi(depth: int, open_tok: str, close_tok: str, children: list[tuple[Any, ...]]) -> None:
        if open_tok == "<":
            push_raw_token(depth, "<", next_atom_after(children))
            emit_nodes(depth - 1, children)
            push_raw_token(depth, ">", None)
        elif open_tok == "{":
            inner_depth = depth + 1
            children = open_multi_line(depth, "{", children)
            segs = split_segments(",", children)
            if len(segs) > 1:
                emit_separated_segments(inner_depth, ",", segs)
            else:
                colon_split = split_top_colon(children)
                if colon_split is not None:
                    lhs, rhs = colon_split
                    fc = first_code(lhs)
                    is_string_key = fc is not None and fc[0] == "atom" and fc[1].startswith('"')
                    if is_string_key:
                        emit_nodes(inner_depth, children)
                    else:
                        emit_nodes(inner_depth, lhs)
                        push_raw_token(inner_depth, ":", None)
                        rhs_codes = [x for x in rhs if not is_trivia(x)]
                        lead_has_comment = False
                        for x in rhs:
                            if not is_trivia(x):
                                break
                            if x[0] == "comment":
                                lead_has_comment = True
                        attach_opener = (
                            not lead_has_comment
                            and len(rhs_codes) == 1
                            and rhs_codes[0][0] == "group"
                            and rhs_codes[0][1] in ("{", "(", "[")
                        )
                        if attach_opener:
                            emit_nodes(inner_depth, rhs)
                        elif rhs and rhs[0][0] == "comment" and rhs[0][2]:
                            emit_comment(inner_depth, rhs[0][1], True)
                            emit_nodes(inner_depth, rhs[1:])
                        else:
                            flush_line()
                            emit_nodes(inner_depth, rhs)
                else:
                    emit_nodes(inner_depth, children)
            flush_line()
            push_raw_token(depth, "}", None)
        elif open_tok == "[":
            children = open_multi_line(depth, "[", children)
            emit_separated_segments(depth, ",", split_segments(",", children))
            flush_line()
            push_raw_token(depth, "]", None)
        else:
            children = open_multi_line(depth, "(", children)
            emit_separated_segments(depth, ";", split_segments(";", children))
            flush_line()
            push_raw_token(depth, ")", None)

    def emit_separated_segments(depth: int, sep: str, segs: list[tuple[list[tuple[Any, ...]], bool]]) -> None:
        for seg_nodes, has_sep in segs:
            core, trailing_trivia = strip_trailing_trivia(seg_nodes)
            if not core:
                emit_nodes(depth, trailing_trivia)
            else:
                emit_nodes(depth, core)
                if has_sep:
                    push_raw_token(depth, sep, None)
                emit_nodes(depth, trailing_trivia)
                flush_line()

    def emit_nodes(depth: int, ns: list[tuple[Any, ...]]) -> None:
        i = 0
        while i < len(ns):
            n = ns[i]
            if n[0] == "blank":
                emit_blank()
                i += 1
            elif n[0] == "comment":
                emit_comment(depth, n[1], n[2])
                i += 1
            elif n[0] == "group":
                rendered = inline_nodes([n], 72)
                if rendered is not None:
                    push_inline_group(depth, n[1], n[2], rendered)
                else:
                    emit_group_multi(depth, n[1], n[2], n[3])
                i += 1
            else:
                t = n[1]
                if t == ";":
                    push_raw_token(depth, ";", None)
                    if i + 1 < len(ns) and ns[i + 1][0] == "comment" and ns[i + 1][2]:
                        emit_comment(depth, ns[i + 1][1], True)
                        i += 2
                    else:
                        flush_line()
                        i += 1
                else:
                    push_raw_token(depth, t, next_atom_after(ns, i + 1))
                    i += 1

    top_segs = split_segments(";", tree)
    emit_separated_segments(0, ";", top_segs)
    flush_line()
    out = "\n".join(lines) + "\n"

    if not _same_syntax(original, Parser(lex(out)).parse_program()):
        raise SyntaxErr("formatting changed the parsed program")
    return out


def run(
    src: str,
    globals_env: dict[str, Expr] | None = None,
    *,
    sandbox: bool = False,
    budget: Budget | None = None,
    check_only: bool = False,
    tabs: bool = False,
) -> Expr | None:
    if tabs:
        # Use the very same layout grammar as the Lean executable.
        from newfoundjson import from_tabs, NewfoundJSONError
        try:
            if globals_env and "Flatten" in globals_env:
                # Tell the layout reader that the host shadows the special form.
                # Discard the declaration before the prototype resolves names.
                src = from_tabs("Flatten := null;\n" + src).partition(";")[2].lstrip()
            else:
                src = from_tabs(src)
        except FileNotFoundError as exc:
            raise SyntaxErr("tab syntax needs the native reader; run ./native/build.sh") from exc
        except NewfoundJSONError as exc:
            raise SyntaxErr(str(exc)) from exc
    active_budget = budget if budget is not None else (Budget() if sandbox else None)
    try:
        return _run(src, globals_env, sandbox, active_budget, check_only)
    except RecursionError as exc:
        # Flat operator chains can exhaust the Python stack without deep brackets.
        raise BudgetErr("interpreter recursion limit exceeded") from exc
    except OverflowError as exc:
        raise EvalErr("arithmetic result out of range") from exc


def _eval_root(expr: Expr, env: dict[str, Expr], budget: Budget | None) -> Expr:
    """Apply the optional one-layer flatten exactly once, outside eval_expr."""
    if not _is_flatten(expr, env):
        return eval_expr(expr, env, budget)
    if budget is not None:
        budget.tick()
    rows = eval_expr(expr.arg, env, budget, 1)
    if not isinstance(rows, Array):
        raise EvalErr("Flatten expects an array of arrays")
    if budget is not None:
        budget.tick(len(rows.items))
    size = 0
    for row in rows.items:
        if not isinstance(row, Array):
            raise EvalErr("Flatten expects an array of arrays")
        size += len(row.items)
    if budget is not None:
        # Charge all new slots before allocating the output spine.
        budget.tick(size)
        budget.alloc(size + 1)
    return Array(tuple(item for row in rows.items for item in row.items))


def _run(
    src: str, globals_env: dict[str, Expr] | None, sandbox: bool,
    budget: Budget | None, check_only: bool,
) -> Expr | None:
    _check_input_size(src, budget)
    tokens = lex(src, max_tokens=budget.max_tokens if budget else None)
    precheck_tokens(
        tokens,
        sandbox=sandbox,
        max_nesting=budget.max_nesting if budget else None,
    )
    prog = Parser(tokens, budget).parse_program()
    # Both modes check the same unevaluated definitions. A name enters scope
    # only after its entire right-hand side has passed the checks.
    definitions = dict(globals_env or {})
    checker = _PurityChecker(definitions)
    for name, rhs, _ in prog.defs:
        if name in definitions:
            raise StratErr(f"duplicate definition '{name}'")
        _check_root(rhs, definitions)
        checker.infer(rhs)
        definitions[name] = rhs

    _check_root(prog.expr, definitions)
    checker.infer(prog.expr)
    if check_only:
        return None

    genv = dict(globals_env or {})
    for name, rhs, _ in prog.defs:
        genv[name] = _eval_root(rhs, genv, budget)
    res = _eval_root(prog.expr, genv, budget)
    if budget is not None:
        check_output_size(res, budget.max_output_nodes)
    return res


def run_self_tests() -> None:
    # 1. Core semantics + higher-order Church arithmetic
    assert fmt(run('{"a": [-1], "b": [true, null, "ok"]}')) == '{"a": [-1], "b": [true, null, "ok"]}'
    assert fmt(run("(2 + 3) * 4 - 2-1")) == "17"
    assert fmt(run("""
        TWO   := {$f: {$x: <$f> <$f> $x}};
        THREE := {$f: {$x: <$f> <$f> <$f> $x}};
        INC   := {x: x + 1};
        <<<THREE> TWO> INC> 0
    """)) == "8"

    # 2. Multi-environment config overlay in sandbox mode
    overlay_src = """
        BASE_SVC := {
          "replicas": 1,
          "net": {"host": "0.0.0.0", "port": 8080, "tls": false},
          "features": {"canary": false, "rate_limit": 100}
        };
        ENV_OVERLAY := {
          "prod": {"replicas": 6, "net": {"port": 443, "tls": true}},
          env:    {"replicas": 1}
        };
        SERVICES := [{"name": "gateway"}, {"name": "worker", "features": {"canary": true}}];
        RENDER := {[env, svc]:
          m := BASE_SVC <Merge> svc <Merge> (<ENV_OVERLAY> env);
          m <Merge> {
            "env": env,
            "secure": <<m> "net"> "tls" <And> (<<m> "net"> "port" == 443 <Or> <<m> "net"> "port" == 8443),
            "features": {"rate_limit": if env == "prod" <And> <Not> <<m> "features"> "canary" (5000) else (250)}
          }
        };
        <<Map> {s: <RENDER> ["prod", s]}> SERVICES
    """
    rendered = json.loads(fmt(run(overlay_src, sandbox=True)))
    assert rendered[0]["secure"] is True and rendered[0]["features"]["rate_limit"] == 5000
    assert rendered[1]["features"]["rate_limit"] == 250

    # 3. Expected static & runtime rejections
    def expect(err_cls: type[Exception], code: str, *, sandbox: bool = False, budget: Budget | None = None) -> None:
        try:
            run(code, sandbox=sandbox, budget=budget)
        except err_cls:
            return
        raise AssertionError(f"Expected {err_cls.__name__} for: {code!r}")

    expect(StratErr, "{$x: <$x> $x}")
    expect(StratErr, "{$x: {$y: $x}}")
    expect(PurityErr, "<{x: x}> {y: y}")
    expect(PurityErr, "<If> [true, 42, <{x: x}> {y: y}]")
    expect(EvalErr, "<<{$f: {z: <$f> {y: y}}}> {x: x}> null")  # indirect leak caught by runtime backstop
    expect(SandboxErr, "{$f: {$x: <$f> $x}}", sandbox=True)
    expect(SandboxErr, "[" * 100 + "1" + "]" * 100, sandbox=True)
    expect(SandboxErr, '"' + "a" * 70_000 + '"', sandbox=True)

    dup_bomb = "1"
    for i in range(16):
        dup_bomb = f"<{{x{i}: [x{i}, x{i}]}}> ({dup_bomb})"
    expect(BudgetErr, dup_bomb, sandbox=True, budget=Budget(max_steps=50_000, max_output_nodes=1_000))

    sq_bomb = "2"
    for i in range(10):
        sq_bomb = f"<{{x{i}: x{i} * x{i}}}> ({sq_bomb})"
    expect(BudgetErr, sq_bomb, sandbox=True, budget=Budget(max_int_bits=128))

    print("All self-tests passed.")


# =============================================================================
# 9. CLI
# =============================================================================

def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        prog="NewfoundJSON",
        description="NF-stratified JSON superset with finitary data variables and sandbox mode.",
    )
    ap.add_argument("file", nargs="?", help="Input file (reads stdin if omitted and -e is not set)")
    ap.add_argument("-e", "--expr", help="Evaluate expression directly from the command line")
    ap.add_argument("--sandbox", action="store_true", help="Forbid $-variables and enforce resource budgets")
    ap.add_argument("--check-only", action="store_true", help="Check scope, stratification and finitary arguments without evaluating")
    ap.add_argument("--fmt", action="store_true", help="Format ordinary .nfj with four spaces per positive depth")
    ap.add_argument("--tabs", action="store_true", help="Use the native tab reader (automatic for .nfjt files)")
    ap.add_argument("--pretty", action="store_true", help="Pretty-print finitary JSON output")
    ap.add_argument("--max-steps", type=int, default=5_000, help="Step budget in --sandbox mode (default: 5000)")
    ap.add_argument("--max-output", type=int, default=2_000, help="Output node budget in --sandbox mode (default: 2000)")
    ap.add_argument("--self-test", action="store_true", help="Run built-in test suite and exit")
    args = ap.parse_args(argv)

    if args.self_test:
        run_self_tests()
        return 0

    try:
        if args.expr is not None:
            src = args.expr
        elif args.file:
            with open(args.file, encoding="utf-8") as fh:
                src = fh.read()
        else:
            src = sys.stdin.read()

        budget = None
        if args.sandbox:
            budget = Budget(max_steps=args.max_steps, max_output_nodes=args.max_output)
        tabs = args.tabs or (args.expr is None and bool(args.file and args.file.endswith(".nfjt")))
        if args.fmt:
            if tabs or args.check_only or args.pretty:
                raise SyntaxErr("--fmt cannot be combined with --tabs, .nfjt, --check-only, or --pretty")
            sys.stdout.write(format_nfj(src, budget=budget))
            return 0
        res = run(src, sandbox=args.sandbox, budget=budget, check_only=args.check_only, tabs=tabs)
        if args.check_only:
            print("OK")
        else:
            assert res is not None
            rendered = fmt(res)
            if args.pretty and is_pure_json(res):
                rendered = json.dumps(json.loads(rendered), indent=2)
            print(rendered)
    except (NewfoundJSONErr, OSError, ValueError, RecursionError) as err:
        print(f"{type(err).__name__}: {err}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
