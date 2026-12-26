#!/usr/bin/env python3
"""Reproduce all ten examples, including a witness for every maximum."""
import argparse
import subprocess
from pathlib import Path
from size import check, decode, wire, conform

ROOT = Path(__file__).resolve().parent
NATIVE = ROOT.parent.parent / "native" / "nfj"
EXAMPLES = ROOT / "examples"


def read(p):
    return decode(p.read_text(encoding="utf-8"))


def load(c):
    folder = EXAMPLES / c["case"]
    return ((folder/"transform.nfj").read_text(encoding="utf-8"),
            read(folder/"schema.json"), read(folder/"input.json"), read(folder/"expected.json"))


def full(s):
    """Fill these ten contracts, in particular the byte quotas of opaque fields."""
    if "properties" in s:
        return {k: full(v) for k, v in s["properties"].items()}
    if "items" in s:
        return [full(s["items"]) for _ in range(s["maxItems"])]
    if s["type"] == "boolean":
        return False
    n = s["x-maxEncodedBytes"]
    if s["type"] == "object":
        return {"v": "x" * (n - len('{"v": ""}'))}
    if s["type"] == "integer":
        return int("9"*n)
    return "x"*(n-2)


def witness(name, schema):
    v = full(schema)
    if name == "03-alerts":
        v["failed"] = True
    if name == "06-consent":
        v["consent"] = True
    if name == "10-returns":
        for row in v["returns"]:
            row["reason"] = "damaged"
    return v


def compare_native(prog, schema, value, payload):
    # Differential oracle for test fixtures only. The tool binds data as an AST.
    text = "INPUT := " + wire(conform(schema, value)) + ";\n" + prog
    out = subprocess.check_output([NATIVE], input=text.encode())
    assert out == payload + b"\n", (out[:120], payload[:120])


def run(compare=False):
    results = []
    for c in read(EXAMPLES/"cases.json"):
        name, lim = c["case"], c["limit"]
        prog, schema, sample, expected = load(c)
        large = witness(name, schema)
        r, out = check(prog, schema, inputs=[sample, large])
        assert decode(out[0]) == expected, name
        assert len(out[1]) == r["bound"], name
        assert decode(out[1]) is not None
        if compare:
            compare_native(prog, schema, sample, out[0])
            compare_native(prog, schema, large, out[1])
        gate, gated = check(prog, schema, lim, [sample])
        assert gate["admitted"] == (len(out[1]) <= lim)
        assert gated == ([out[0]] if gate["admitted"] else [])
        assert check(prog, schema, len(out[1]))[0]["admitted"]
        assert not check(prog, schema, len(out[1])-1)[0]["admitted"]
        results.append({**c, **gate, "sample":len(out[0]), "witness":len(out[1])})
    return results


def report(results):
    yield "# Ten payload transformations"
    yield ""
    yield ("All sizes count bytes in the compact native JSON payload. Each example includes "
           "a normal request and a generated request that reaches the bound exactly. "
           "The limits illustrate deployment choices. Change them to match the receiving system.")
    yield ""
    yield "| Transformation | Sample | Bound | Witness | Limit | Decision |"
    yield "|---|---:|---:|---:|---:|---|"
    for r in results:
        name = r["case"]
        decision = "Fits" if r["admitted"] else "Over"
        yield (f"| [{name}](examples/{name}/transform.nfj) | {r['sample']:,} | {r['bound']:,} | "
               f"{r['witness']:,} | {r['limit']:,} | {decision} |")
    yield ""
    yield ("A limit applies to the whole input contract. In the consent example, the "
           "39-byte redacted sample fits, but the consented profile can produce 4,105 bytes. "
           "Lowering the profile cap from 4,000 to 3,991 bytes is sufficient for the 4,096-byte budget.")
    for r in results:
        folder = "examples/" + r["case"]
        yield ""
        yield "## " + r["description"]
        yield ""
        yield (f"[Schema]({folder}/schema.json) · [Sample]({folder}/input.json) · "
               f"[Expected result]({folder}/expected.json)")
        yield ""
        yield "```text"
        yield (EXAMPLES/r["case"]/"transform.nfj").read_text(encoding="utf-8").strip()
        yield "```"
        yield ""
        yield "The inferred bound is `" + r["expression"] + "`."
        for hint in r["suggestions"]:
            yield ""
            yield (f"Reducing `{hint['parameter']}` from {hint['current']} to "
                   f"{hint['suggested']} suffices with the other caps fixed.")
        yield ""
        yield "```bash"
        yield f"python3 size.py {folder}/transform.nfj {folder}/schema.json --limit {r['limit']}"
        yield "```"


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--compare-native", action="store_true")
    ap.add_argument("--markdown", action="store_true")
    args = ap.parse_args()
    results = run(args.compare_native)
    if args.markdown:
        print("\n".join(report(results)))
    else:
        print(f"{'Case':17} {'Sample':>10} {'Bound':>10} {'Witness':>10} {'Quota':>10}   Decision")
        for r in results:
            print(f"{r['case']:17} {r['sample']:10,} {r['bound']:10,} {r['witness']:10,}"
                  f" {r['limit']:10,}   {'fits' if r['admitted'] else 'over'}")
        print(f"{len(results)} matching outputs and tight bounds.")
        if args.compare_native:
            print(f"{2*len(results)} byte-for-byte comparisons with the ordinary native CLI passed.")
