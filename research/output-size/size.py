#!/usr/bin/env python3
"""Check a NewfoundJSON transformation against a closed input schema."""
import argparse
import json
import math
import subprocess
import sys
from pathlib import Path

CORE = Path(__file__).resolve().with_name("nfj-size-core")


def unique(pairs):
    out = {}
    for key, val in pairs:
        if key in out:
            raise ValueError(f"duplicate JSON key {key!r}")
        out[key] = val
    return out


def decode(s):
    def reject(x):
        raise ValueError(f"invalid JSON number {x}")
    return json.loads(s, object_pairs_hook=unique, parse_constant=reject)


def wire(x):
    return json.dumps(x, ensure_ascii=True, allow_nan=False, separators=(",", ":"))


def natural(x, path):
    if type(x) is not int or x < 0:
        raise ValueError(f"{path} needs a nonnegative integer")
    return x


def field(path, k):
    return path + ("." + k if k.isascii() and k.isidentifier() else "[" + wire(k) + "]")


def lower(s, path="INPUT"):
    """Translate the supported JSON Schema fragment and reject unknown keywords."""
    if not isinstance(s, dict):
        raise ValueError(f"{path} needs a schema object")
    typ = s.get("type")
    if "type" in s and not isinstance(typ, str):
        raise ValueError(f"{path} must specify a single type")
    keys = s.keys() - {"type", "title", "description", "$schema"}
    if typ == "array" and keys == {"items", "maxItems"}:
        name = path + ".maxItems"
        return ["array", name, natural(s["maxItems"], name), lower(s["items"], path + "[]")]
    if typ == "object" and keys == {"properties", "additionalProperties", "required"}:
        props, req = s["properties"], s["required"]
        if (s["additionalProperties"] is not False or not isinstance(props, dict)
                or not isinstance(req, list) or not all(isinstance(k, str) for k in req)
                or sorted(req) != sorted(props)):
            raise ValueError(f"{path} must be closed and require every property exactly once")
        return ["object", [[k, lower(v, field(path, k))] for k, v in props.items()]]
    if not keys and typ in ("boolean", "null"):
        return ["fixed", 5 if typ == "boolean" else 4]
    if typ == "string" and keys == {"maxLength"}:
        # At most two JSON UTF-16 escapes per Unicode scalar, plus the quotes.
        return ["atom", path + ".bytes", False, 2 + 12 * natural(s["maxLength"], path)]
    if keys == {"x-maxEncodedBytes"} and typ in (
            None, "string", "integer", "number", "object", "array", "boolean", "null"):
        cap = natural(s["x-maxEncodedBytes"], path)
        if typ in ("string", "integer", "number", "boolean", "null"):
            return ["atom", path + ".bytes", typ == "integer", cap]
        return ["bytes", path + ".bytes", cap]
    raise ValueError(f"{path} has unsupported or missing schema constraints")


def conform(s, v, path="INPUT"):
    """Extra host-side type checks. Lean independently validates the shape and caps."""
    typ = s.get("type")
    valid = {None: True, "null": v is None, "boolean": type(v) is bool,
             "integer": type(v) is int, "number": type(v) in (int, float),
             "string": isinstance(v, str), "object": isinstance(v, dict),
             "array": isinstance(v, list)}
    if not valid[typ]:
        raise ValueError(f"{path} must have type {typ}")
    if isinstance(v, float) and not math.isfinite(v):
        raise ValueError(f"{path} must be finite")
    if "properties" in s:
        props = s["properties"]
        if v.keys() != props.keys():
            raise ValueError(f"{path} must contain exactly {list(props)}")
        return {k: conform(sub, v[k], field(path, k)) for k, sub in props.items()}
    if "items" in s:
        if len(v) > s["maxItems"]:
            raise ValueError(f"{path} exceeds maxItems")
        return [conform(s["items"], item, f"{path}[{i}]") for i, item in enumerate(v)]
    if "maxLength" in s and len(v) > s["maxLength"]:
        raise ValueError(f"{path} exceeds maxLength")
    return v


def run_core(program, shape, limit=None, values=(), fuel=256):
    """One plan, zero or more JSON payloads. Each payload is returned as native bytes."""
    if limit is not None:
        natural(limit, "limit")
    req = dict(program=program, schema=shape, limit=limit, fuel=natural(fuel, "fuel"))
    # Transport program and key names as UTF-8. Lean 4.19's metadata parser
    # treats separately escaped surrogates differently from the NFJ lexer.
    data = json.dumps(req, ensure_ascii=False, allow_nan=False) + "\n" + "".join(wire(x) + "\n" for x in values)
    p = subprocess.run([CORE], input=data.encode(), stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if p.returncode not in (0, 1):
        raise ValueError(p.stderr.decode().strip() or f"native checker exited with {p.returncode}")
    head, *payloads = p.stdout.splitlines()
    report = decode(head)
    if report["admitted"] != (p.returncode == 0):
        raise ValueError("inconsistent response")
    if report["admitted"] and len(payloads) != len(values):
        raise ValueError("missing native result")
    return report, payloads


def evaluate(b, name=None, value=None):
    if isinstance(b, int):
        return b
    op, x, y = b
    if op == "param":
        return value if x == name else y
    a, c = evaluate(x, name, value), evaluate(y, name, value)
    return a+c if op == "+" else a*c if op == "*" else max(a, c)


def variables(b):
    if isinstance(b, list):
        op, a, c = b
        if op == "param":
            yield a, c
        else:
            yield from variables(a)
            yield from variables(c)


def display(b):
    if isinstance(b, int):
        return str(b)
    op, x, y = b
    if op == "param":
        return x
    if op == "max":
        return f"max({display(x)}, {display(y)})"
    if op == "*":
        return f"({display(x)} * {display(y)})"
    def terms(q):
        if isinstance(q, list) and q[0] == "+":
            yield from terms(q[1])
            yield from terms(q[2])
        else:
            yield q
    parts = list(terms(b))
    fixed = sum(t for t in parts if isinstance(t, int))
    expr = [display(t) for t in parts if not isinstance(t, int)]
    if fixed or not expr:
        expr.append(str(fixed))
    return "(" + " + ".join(expr) + ")"


def suggestions(b, quota):
    # Only the displayed advice uses this search. Admission is always decided by Lean.
    for name, cap in dict(variables(b)).items():
        if not name.endswith(".maxItems") or evaluate(b, name, 0) > quota:
            continue
        lo, hi = 0, cap
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if evaluate(b, name, mid) <= quota:
                lo = mid
            else:
                hi = mid - 1
        if lo < cap:
            yield dict(parameter=name, current=cap, suggested=lo)


def check(program, schema, limit=None, inputs=(), fuel=256):
    shape = lower(schema)
    values = [conform(schema, v) for v in inputs]
    r, outputs = run_core(program, shape, limit, values, fuel)
    b = r["formula"]
    if evaluate(b) != r["bound"]:
        raise ValueError("formula and native bound disagree")
    r.update(expression=display(b), parameters=dict(variables(b)), limit=limit,
             suggestions=[] if r["admitted"] else list(suggestions(b, limit)),
             actualBytes=[len(x) for x in outputs])
    return r, outputs


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("program", type=Path)
    ap.add_argument("schema", type=Path)
    ap.add_argument("--limit", type=int, help="payload quota in UTF-8 bytes")
    ap.add_argument("--fuel", type=int, default=256, help="maximum analysis depth (default 256)")
    data = ap.add_mutually_exclusive_group()
    data.add_argument("--input", type=Path, help="one external JSON value")
    data.add_argument("--jsonl", type=Path, help="one external JSON value per line")
    ap.add_argument("--json", action="store_true", help="report in JSON, including any outputs")
    a = ap.parse_args()
    try:
        if not CORE.is_file():
            raise ValueError("missing nfj-size-core, run ./build.sh first")
        inputs = []
        if a.input:
            inputs = [decode(a.input.read_text(encoding="utf-8"))]
        if a.jsonl:
            inputs = [decode(x) for x in a.jsonl.read_text(encoding="utf-8").split("\n") if x.strip()]
        r, outputs = check(a.program.read_text(encoding="utf-8"),
                           decode(a.schema.read_text(encoding="utf-8")), a.limit, inputs, a.fuel)
        if a.json:
            print(wire(dict(r, outputs=[decode(x) for x in outputs])))
        else:
            log = sys.stderr if a.input or a.jsonl else sys.stdout
            print("Formula   ", r["expression"], file=log)
            for name, cap in r["parameters"].items():
                print(f"  {name} = {cap:,}", file=log)
            print(f"Upper bound    {r['bound']:,} bytes", file=log)
            if r["limit"] is not None:
                print(f"Output limit   {a.limit:,} bytes", file=log)
                print("CERTIFIED" if r["admitted"] else "LIMIT NOT CERTIFIED", file=log)
            for hint in r["suggestions"]:
                print(f"Try {hint['parameter']} = {hint['suggested']} with other caps unchanged.", file=log)
            for out in outputs:
                sys.stdout.buffer.write(out + b"\n")
        return 0 if r["admitted"] else 1
    except (OSError, ValueError, RecursionError, OverflowError) as e:
        print("nfj-size:", e, file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
