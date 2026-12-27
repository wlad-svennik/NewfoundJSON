#!/usr/bin/env python3
"""A static duplication-depth check for NewfoundJSON. No evaluation is used."""
from __future__ import annotations
import argparse
from collections import defaultdict, deque
from dataclasses import dataclass, field
from pathlib import Path
import sys

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO))
import NewfoundJSON as nf  # noqa: E402


DEFAULT_DEPTH = 6
TEST_OPS = {"==", "!="}
FOLD_OPS = {"+", "-", "/"}
BUILTINS = nf.BUILTINS | TEST_OPS | FOLD_OPS


def reads_state(e, state):
    """Syntactic dependence used to choose a proposal, never to waive a check."""
    if not state:
        return False
    if isinstance(e, nf.Var):
        return e.name in state
    if isinstance(e, nf.Lam):
        return reads_state(e.body, state.difference(names(e.pat)))
    if isinstance(e, nf.App):
        return reads_state(e.fn, state) or reads_state(e.arg, state)
    if isinstance(e, nf.BinOp):
        return reads_state(e.left, state) or reads_state(e.right, state)
    if isinstance(e, nf.UnaryOp):
        return reads_state(e.operand, state)
    if isinstance(e, nf.Array):
        return any(reads_state(x, state) for x in e.items)
    if isinstance(e, nf.Obj):
        return any(reads_state(v, state) for _, v in e.pairs) or (
            e.fallback is not None and reads_state(nf.Lam(*e.fallback), state))
    return False


def aliases(pat, arg, state):
    if isinstance(pat, nf.PTuple) and isinstance(arg, nf.Array):
        for p, x in zip(pat.pats, arg.items):
            yield from aliases(p, x, state)
    elif reads_state(arg, state):
        yield from names(pat)


def structural_program(program):
    """Choose checked arithmetic nodes for factors built from input data.

    A let is an immediate application. A separate two-slot lambda may
    be a Fold step, whose first pattern binds the previous state.
    """
    fold = product = False

    def visit(e, state=frozenset(), arg=None):
        nonlocal fold, product
        if isinstance(e, nf.Var):
            fold |= e.is_global and e.name == "Fold"
        elif isinstance(e, nf.BinOp):
            product |= e.op == "*"
            x, y = visit(e.left, state), visit(e.right, state)
            if e.op in TEST_OPS or (light and e.op in FOLD_OPS and
                    (not product or reads_state(e, state))):
                return nf.App(nf.Var(e.op, is_global=True), nf.Array((x, y)))
            return nf.BinOp(e.op, x, y)
        elif isinstance(e, nf.UnaryOp):
            return nf.UnaryOp(e.op, visit(e.operand, state))
        elif isinstance(e, nf.Lam):
            inside = state.difference(names(e.pat))
            if light and product:
                if arg is not None:
                    inside = inside.union(aliases(e.pat, arg, state))
                elif isinstance(e.pat, nf.PTuple) and len(e.pat.pats) == 2:
                    inside = inside.union(names(e.pat.pats[0]))
            return nf.Lam(e.pat, visit(e.body, inside))
        elif isinstance(e, nf.App):
            return nf.App(visit(e.fn, state, e.arg), visit(e.arg, state))
        elif isinstance(e, nf.Array):
            return nf.Array(tuple(visit(x, state) for x in e.items))
        elif isinstance(e, nf.Obj):
            fb = visit(nf.Lam(*e.fallback), state) if e.fallback else None
            return nf.Obj(tuple((k, visit(v, state)) for k, v in e.pairs),
                          None if fb is None else (fb.pat, fb.body))
        return e

    def project():
        defs = tuple((z, visit(e), ts) for z, e, ts in program.defs)
        return nf.Program(defs, visit(program.expr), program.expr_tokens)

    light = False
    result = project()
    if fold:
        light = True
        return project()
    return result


def add_depth_argument(parser):
    parser.add_argument("-d", "--depth", type=int, default=DEFAULT_DEPTH,
                        help="maximum duplication depth (default %(default)s)")


class DepthError(ValueError):
    """An abstract copy path crossed the proposed bound."""


@dataclass(frozen=True, slots=True)
class Tag:
    kind: str  # S scalar, B builtin, L closure, O object, A array, P partial Map, F partial Filter, D partial Fold, M mask
    site: int
    h: tuple[int, ...]
    width: int = 0
    _hash: int = field(init=False, repr=False, compare=False)

    def __post_init__(self):
        # Tags are immutable and occur in many ports and dependency keys.
        object.__setattr__(self, "_hash", hash((self.kind, self.site, self.h, self.width)))

    def __hash__(self):
        return self._hash


def scalar(rank, mark=0):
    return Tag("S", 0, (0,) * rank, mark)


def names(p):
    if isinstance(p, nf.PVar):
        yield p.name
    else:
        for q in p.pats:
            yield from names(q)


class Analysis:
    """Monotone propagation of possible values. Every installed rule is finite."""

    def __init__(self, program, bound):
        if bound < 0:
            raise ValueError("depth must be nonnegative")
        program = structural_program(program)
        self.program = program
        self.bound = bound
        self.peak = 0
        self.sites = [None]
        self.number = {}
        self.uses = defaultdict(list)
        self.free = {}
        self.fallback = {}
        self.keys = set()
        for _, e, _ in program.defs:
            self.index(e, {})
        self.index(program.expr, {})
        self.facts = defaultdict(set)
        self.readers = defaultdict(list)
        self.object_keys = defaultdict(list)
        self.field_readers = defaultdict(list)
        self.queue = deque()
        self.done = set()

    def index(self, e, env):
        """Number the occurrence tree and resolve each name lexically."""
        i = len(self.sites)
        assert id(e) not in self.number
        self.number[id(e)] = i
        self.sites.append(e)
        if isinstance(e, nf.Var):
            if e.is_global and e.name in BUILTINS:
                return set()
            self.uses[0 if e.is_global else env[e.name], e.name].append(i)
            return {i}
        if isinstance(e, nf.Lam):
            local = {x: i for x in names(e.pat)}
            fv = self.index(e.body, env | local)
            for x in local:
                fv.difference_update(self.uses[i, x])
            self.free[i] = frozenset(fv)
            return fv
        if isinstance(e, nf.Array):
            children = e.items
        elif isinstance(e, nf.Obj):
            children = [v for k, v in e.pairs]
            self.keys.update(k for k, v in e.pairs)
            if e.fallback is not None:
                self.fallback[i] = nf.Lam(*e.fallback)
                children.append(self.fallback[i])
        elif isinstance(e, nf.App):
            children = (e.fn, e.arg)
        elif isinstance(e, nf.UnaryOp):
            children = (e.operand,)
        elif isinstance(e, nf.BinOp):
            children = (e.left, e.right)
        else:
            assert isinstance(e, nf.Lit)
            return set()
        fv = set()
        for child in children:
            fv.update(self.index(child, env))
        return fv

    def once(self, *key):
        size = len(self.done)
        self.done.add(key)
        return len(self.done) != size

    def emit(self, port, v):
        values = self.facts[port]
        size = len(values)
        values.add(v)
        if size == len(values):
            return
        if isinstance(port[0], Tag) and port[0].kind == "O":
            obj, key = port
            if not size:
                self.object_keys[obj].append(key)
            for fn in self.field_readers.get(obj, ()):
                self.queue.append((fn, (key, v)))
        self.peak = max(self.peak, len(v.h))
        for fn in self.readers.get(port, ()):
            self.queue.append((fn, v))

    def watch(self, port, fn):
        self.readers[port].append(fn)
        for v in self.facts[port]:
            self.queue.append((fn, v))

    def fields(self, obj, fn):
        """Deliver each (key, value) once, including later additions by Merge."""
        self.field_readers[obj].append(fn)
        for key in self.object_keys.get(obj, ()):
            for v in self.facts[obj, key]:
                self.queue.append((fn, (key, v)))

    def pairs(self, left, right, fn):
        # Whichever notification runs second emits the pair. Newly added
        # facts go through the queue, so neither loop mutates its input.
        left_seen, right_seen = [], []

        def see_left(v):
            left_seen.append(v)
            for w in right_seen:
                fn(v, w)

        def see_right(w):
            right_seen.append(w)
            for v in left_seen:
                fn(v, w)
        self.watch(left, see_left)
        self.watch(right, see_right)

    def flow(self, src, dst, stamp=None):
        if self.once("flow", src, dst, stamp):
            self.watch(src, lambda v: self.emit(dst, self.copy(v, stamp)
                                                if stamp is not None else v))

    def copy(self, v, stamp):
        # Zero splits a Filter input. Negative stamps are iterator indices.
        if len(v.h) >= self.bound:
            at = ("Filter input" if stamp == 0 else "iterator item " + str(-stamp) if stamp < 0
                  else "occurrence " + str(stamp) + " of " + self.sites[stamp].name)
            raise DepthError(f"copy into {at} can exceed depth {self.bound}")
        # A Filter split can have no populated child slots (e.g. a stuck
        # element). Count the copy itself even if no child is ever emitted.
        self.peak = max(self.peak, len(v.h) + 1)
        if v.kind == "S":
            return scalar(len(v.h) + 1, v.width)
        w = Tag(v.kind, v.site, v.h + (stamp,), v.width)
        if self.once("copy", v, stamp):
            if v.kind == "L":
                # Dormant body code acquires w.h implicitly. Copy every free
                # occurrence, including slots below another uncalled lambda.
                for x in self.free[v.site]:
                    self.flow(("R", x, v.h), ("R", x, w.h), stamp)
            if v.kind == "A":
                for j in range(v.width):
                    self.flow((v, j), (w, j), stamp)
            if v.kind == "O":
                def clone(item):
                    key, child = item
                    self.emit((w, key), self.copy(child, stamp))
                self.fields(v, clone)
            if v.kind in {"P", "F", "D"}:
                self.flow((v, "callback"), (w, "callback"), stamp)
        return w

    def distribute(self, source, binder, name, h):
        uses = self.uses[binder, name]
        for x in uses:
            self.flow(source, ("R", x, h), x if len(uses) > 1 else None)

    def bind(self, fun, pat, a):
        if not self.once("bind", fun, id(pat), a):
            return
        if isinstance(pat, nf.PVar):
            src = ("value", a)
            self.emit(src, a)
            self.distribute(src, fun.site, pat.name, fun.h)
        elif a.kind == "A" and len(pat.pats) == a.width:
            for j, child in enumerate(pat.pats):
                self.watch((a, j), lambda v, q=child: self.bind(fun, q, v))

    def enter(self, e, h):
        i = self.number[id(e)]
        dst = ("R", i, h)
        if self.once("enter", i, h):
            self.queue.append((lambda _: self.install(e, i, h, dst), None))
        return dst

    def install(self, e, i, h, dst):
        if isinstance(e, nf.Var):
            if e.is_global and e.name in BUILTINS:
                self.emit(dst, Tag("B", i, h))
            # Other occurrences receive facts from their binding or a copy.
        elif isinstance(e, nf.Lit):
            self.emit(dst, scalar(len(h)))
        elif isinstance(e, nf.Lam):
            self.emit(dst, Tag("L", i, h))
        elif isinstance(e, nf.Array):
            a = Tag("A", i, h, len(e.items))
            self.emit(dst, a)
            for j, x in enumerate(e.items):
                self.flow(self.enter(x, h), (a, j))
        elif isinstance(e, nf.Obj):
            o = Tag("O", i, h)
            self.emit(dst, o)
            for key, x in e.pairs:
                self.flow(self.enter(x, h), (o, key))
            if i in self.fallback:
                self.flow(self.enter(self.fallback[i], h), (o, None))
        elif isinstance(e, nf.App):
            self.pairs(self.enter(e.fn, h), self.enter(e.arg, h),
                       lambda f, a: self.flow(self.call(f, a), dst))
        elif isinstance(e, nf.UnaryOp):
            self.watch(self.enter(e.operand, h),
                       lambda a: self.emit(dst, scalar(max(len(h), len(a.h)), a.width)))
        elif isinstance(e, nf.BinOp):
            def arithmetic(a, b):
                if a.width and b.width:
                    raise DepthError("two additive dependencies in arithmetic")
                self.emit(dst, scalar(max(len(h), len(a.h), len(b.h)), max(a.width, b.width)))
            self.pairs(self.enter(e.left, h), self.enter(e.right, h), arithmetic)
        else:
            raise TypeError(e)

    def call(self, f, a):
        dst = ("call", f, a)
        if not self.once(*dst):
            return dst
        if f.kind == "L":
            lam = self.sites[f.site]
            self.bind(f, lam.pat, a)
            self.flow(self.enter(lam.body, f.h), dst)
        elif f.kind == "O":
            def lookup(item):
                key, value = item
                if key is None:
                    self.flow(self.call(value, a), dst)
                else:
                    self.emit(dst, value)
            self.fields(f, lookup)
        elif f.kind == "B":
            op = self.sites[f.site].name
            if op in {"Map", "Filter", "Fold"}:
                if op == "Fold":
                    pat = self.sites[a.site].pat if a.kind == "L" else None
                    if not isinstance(pat, nf.PTuple) or len(pat.pats) != 2:
                        raise DepthError("certified Fold requires a [accumulator, item] lambda")
                p = Tag({"Map": "P", "Filter": "F", "Fold": "D"}[op], f.site, f.h)
                self.emit((p, "callback"), a)
                self.emit(dst, p)
            elif op == "If":
                if a.kind == "A" and a.width == 3:
                    for j in (1, 2):
                        self.flow((a, j), dst)
            elif op == "Merge":
                if a.kind == "A" and a.width == 2:
                    def root(o, p):
                        if o.kind == p.kind == "O":
                            self.merge(o, p)
                            self.emit(dst, o)
                    self.pairs((a, 0), (a, 1), root)
            else:
                assert op in BUILTINS
                self.emit(dst, scalar(len(f.h), 1))  # fresh scalar
        elif f.kind == "P" and a.kind == "A":
            out = Tag("A", f.site, f.h, a.width)
            self.emit(dst, out)
            self.callbacks(f, a, out)
        elif f.kind == "D" and a.kind == "A" and a.width == 2:
            # The return port is also the invariant at the start of every
            # turn. Register edges once and propagate until saturation.
            self.flow((a, 0), dst)

            def start(g, t):
                if t.kind != "A":
                    return
                if not t.width:
                    return
                # One abstract turn, charged once per element in the proof.
                part, step = f, g
                if t.width > 1:
                    part, step = self.copy(f, -1), self.copy(g, -1)
                arg = Tag("A", part.site, part.h, 2)
                self.flow(dst, (arg, 0))
                self.flow(self.call(step, arg), dst)
                for i in range(t.width):
                    self.flow((t, i), (arg, 1))
            self.pairs((f, "callback"), (a, 1), start)
        elif f.kind == "F" and a.kind == "A":
            # Abstract all ordered sublists without enumerating Boolean masks.
            outs = [Tag("A", f.site, f.h, w) for w in range(a.width + 1)]
            for out in outs:
                self.emit(dst, out)
            if a.width:
                split = self.copy(a, 0)
                self.callbacks(f, split, Tag("M", f.site, f.h, a.width))

                def keep(i, value):
                    # j survivors precede i, r follow it. Neither can be negative.
                    for j in range(i + 1):
                        for r in range(a.width - i):
                            self.emit((outs[j + 1 + r], j), value)
                for i in range(a.width):
                    self.watch((split, i), lambda value, i=i: keep(i, value))
        return dst

    def callbacks(self, f, a, out):
        for j in range(a.width):
            cb = ("mapped", f, a, j)
            self.flow((f, "callback"), cb, -j-1 if a.width > 1 else None)
            self.pairs(cb, (a, j),
                       lambda g, x, k=j: self.flow(self.call(g, x), (out, k)))

    def merge(self, left, right):
        if left.kind == right.kind == "O" and self.once("merge", left, right):
            def transfer(item):
                key, value = item
                self.emit((left, key), value)
                if key is not None and self.once("overlap", left, right, key):
                    self.pairs((left, key), (right, key), self.merge)
            self.fields(right, transfer)

    def run(self):
        for name, e, _ in self.program.defs:
            self.distribute(self.enter(e, ()), 0, name, ())
        self.enter(self.program.expr, ())
        while self.queue:
            fn, v = self.queue.popleft()
            fn(v)
        return self.peak


def parse(source: str):
    """Check the source before either depth analysis or certificate export."""
    program = nf.Parser(nf.lex(source)).parse_program()
    definitions = {}
    finitary = nf._PurityChecker(definitions)
    for name, rhs, _ in program.defs:
        if name in definitions:
            raise nf.StratErr(f"duplicate definition {name}")
        nf._check_root(rhs, definitions)
        finitary.infer(rhs)
        definitions[name] = rhs
    nf._check_root(program.expr, definitions)
    finitary.infer(program.expr)
    if nf._is_flatten(program.expr, None) or any(nf._is_flatten(e, None) for _, e, _ in program.defs):
        raise DepthError("global Flatten is outside the duplication-depth calculus")
    return program


def check(source: str, depth: int) -> int:
    """Return peak abstract depth or raise DepthError / a NewfoundJSON error."""
    return Analysis(parse(source), depth).run()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    add_depth_argument(p)
    p.add_argument("-e", "--expr")
    p.add_argument("file", nargs="?", type=Path)
    args = p.parse_args()
    if args.expr is not None and args.file:
        p.error("choose a file or -e")
    src = args.expr if args.expr is not None else (
        args.file.read_text(encoding="utf-8") if args.file else sys.stdin.read())
    try:
        peak = check(src, args.depth)
    except DepthError as e:
        sys.exit(f"NOT CERTIFIED: {e}")
    except (nf.NewfoundJSONErr, ValueError, RecursionError) as e:
        sys.exit(f"FRONT END: {e}")
    print(f"CERTIFIED at depth {peak}")


if __name__ == "__main__":
    main()
