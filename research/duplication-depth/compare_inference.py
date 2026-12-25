"""Compare this worklist with a previous checkout, using the same source corpus."""
import argparse
import gc
import importlib.util
import json
from pathlib import Path
from statistics import median
import sys
from time import process_time_ns

import depth
import export


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    sys.modules[name] = m
    spec.loader.exec_module(m)
    return m


def previous(path):
    # Each exporter needs its own worklist and Tag class.
    sys.modules["depth"] = load("previous_depth", path / "depth.py")
    try:
        return load("previous_export", path / "export.py")
    finally:
        sys.modules["depth"] = depth


def sparse(n):
    return "[" + ",".join(f'<{{"k{i}":{i}}}> "k{i}"' for i in range(n)) + "]"


def outcome(module, program, limit):
    a = module.Producer(program, limit)
    c = module.Compiler(a)
    try:
        peak = a.run()
    except module.depth.DepthError:
        return None
    ev = c.evidence(limit)
    # Compare entire rows, allowing different discovery order for named ports.
    for k in ("res", "kids"):
        ev[k].sort(key=repr)
    return peak, c.source, ev


def exercise(old, corpus):
    cases = corpus + [sparse(20)]
    for op in ('{"x":0}', '{"x":{"y":0}}', '{}', '{"a":1, k:[k,k]}'):
        for extra in ('{"x":{"z":1}}', '{"late":1}', '{"a":2, k:k}', '{}'):
            m = f'({op} <Merge> {extra})'
            cases += [f'<{m}> "x"', f'A={m}; [<A> "x",<A> "a"]',
                      f'<<Map> {m}> ["x","y"]', f'let $a={m} in [$a,$a]']
    accepted = rejected = 0
    for src in cases:
        p = export.parse(src)
        for d in range(7):
            before = outcome(old, p, d)
            after = outcome(export, p, d)
            if before != after:
                raise AssertionError((src, d, before, after))
            if before is None:
                rejected += 1
            else:
                accepted += 1
    print(f"Matched {len(cases)} sources at depths 0 through 6 "
          f"({accepted} equal peaks and proposals, {rejected} equal refusals).")


def timing(old, corpus):
    print("case depth old_ms new_ms ratio old_subscriptions new_subscriptions")
    runs = [(i, d, corpus[i]) for i, d in [(42, 3), (43, 3), (44, 6), (45, 6),
                                           (65, 2), (66, 2)]]
    runs.extend((f"sparse{n}", 0, sparse(n)) for n in (32, 128, 256))
    for name, d, src in runs:
        p = export.parse(src)
        times = [[], []]
        subs = [0, 0]
        for repeat in range(11):
            for j in (repeat % 2, 1 - repeat % 2):
                gc.collect()
                producer = (old, export)[j].Producer
                start = process_time_ns()
                a = producer(p, d)
                peak = a.run()
                times[j].append((process_time_ns() - start) / 1e6)
                if peak != d:
                    raise AssertionError((name, peak, d))
                subs[j] = sum(map(len, a.readers.values())) + sum(
                    map(len, getattr(a, "field_readers", {}).values()))
                del a
        x, y = map(median, times)
        print(f"{name} {d} {x:.3f} {y:.3f} {x/y:.2f} {subs[0]} {subs[1]}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path, help="previous research/duplication-depth folder")
    args = parser.parse_args()
    ref = previous(args.reference.resolve())
    programs = json.loads((depth.REPO / "native/programs.json").read_text())
    exercise(ref, programs)
    timing(ref, programs)
