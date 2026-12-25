#!/usr/bin/env python3
"""Measure the level span of the core syntax without expanding global definitions."""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
import NewfoundJSON as nf  # noqa: E402


@dataclass(frozen=True)
class Interval:
    low: int = 0
    high: int = 0

    @property
    def width(self) -> int:
        return self.high - self.low

    def include(self, child: Interval, shift: int = 0) -> Interval:
        return Interval(min(self.low, child.low + shift), max(self.high, child.high + shift))


def interval(expr: nf.Expr, env: dict[str, Interval]) -> Interval:
    """Include the root at 0. Local variables contribute their use site only."""
    root = Interval()

    def visit(t: nf.Expr) -> Interval:
        return interval(t, env)

    if isinstance(expr, nf.Var):
        return env.get(expr.name, root) if expr.is_global else root
    if isinstance(expr, nf.Lit):
        return root
    if isinstance(expr, nf.Lam):
        return root.include(visit(expr.body), -1)
    if isinstance(expr, nf.App):
        return root.include(visit(expr.fn), 1).include(visit(expr.arg))
    if isinstance(expr, nf.Array):
        for item in expr.items:
            root = root.include(visit(item))
        return root
    if isinstance(expr, nf.Obj):
        # Even an empty object has a field-list terminator one level lower.
        out = root.include(root, -1)
        for _, value in expr.pairs:
            out = out.include(visit(value), -1)
        if expr.fallback is not None:
            out = out.include(visit(expr.fallback[1]), -1)
        return out
    # The native tree represents arithmetic as a primitive call.
    if isinstance(expr, nf.UnaryOp):
        return Interval(0, 1).include(visit(expr.operand))
    if isinstance(expr, nf.BinOp):
        return Interval(0, 1).include(visit(expr.left)).include(visit(expr.right))
    raise TypeError(expr)


def measure(source: str) -> dict[str, Interval]:
    """Check source and return the relative interval for every evaluated root."""
    program = nf.Parser(nf.lex(source)).parse_program()
    # Permit a free INPUT as a data parameter. A source definition takes precedence.
    params = {} if any(x == "INPUT" for x, _, _ in program.defs) else {"INPUT": nf.Lit(None)}
    nf.run(source, globals_env=params, check_only=True)
    env = {}
    for name, rhs, _ in program.defs:
        env[name] = interval(rhs, env)
    env["<result>"] = interval(program.expr, env)
    return env


def span(source: str) -> int:
    return max(i.width for i in measure(source).values())


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("file", nargs="?", type=Path)
    group.add_argument("-e", "--expression")
    args = parser.parse_args()
    try:
        source = args.file.read_text(encoding="utf-8") if args.file else args.expression
        rows = measure(source)
    except (OSError, nf.NewfoundJSONErr, RecursionError, ValueError) as exc:
        parser.error(str(exc))
    for name, r in rows.items():
        label = "Fold" if name == "Fold#global" else name
        print(f"{label:18} [{r.low:3}, {r.high:3}]   span {r.width}")
    h = max(r.width for r in rows.values())
    print(f"Program span {h}. Output growth upper bound E_{max(h-1, 0)}(poly(n)) for fixed source.")


if __name__ == "__main__":
    main()
