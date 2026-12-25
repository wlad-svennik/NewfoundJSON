#!/usr/bin/env python3
"""Reproduce the static estimate, two measurements and admission boundaries."""
import argparse
from demo import EXAMPLES, compare_native, load, witness
from size import check, decode, wire

CASES = sorted(p.name for p in EXAMPLES.glob("[0-9][0-9]-*") if p.is_dir())


def dense(cap):
    """A legal opaque record with many nodes instead of one long string."""
    def example(n):
        return {"v": [{} for _ in range(n)]}
    x = example((cap - 7) // 4)
    assert len(wire(x)) <= cap
    return x


def stress(name, schema):
    if name == "12-region-routing":
        return ["sin"] * schema["maxItems"]
    if name == "14-tenant-gateway":
        return {"seats": 9999, "tier": "other"}
    x = witness(name, schema)
    if name == "01-orders":
        p = schema["properties"]
        x["order"] = dense(p["order"]["x-maxEncodedBytes"])
        x["items"] = [dense(p["items"]["items"]["x-maxEncodedBytes"])
                      for _ in range(p["items"]["maxItems"])]
    elif name == "02-payments":
        x["data"]["payment"]["billing"] = dense(512)
    elif name == "06-consent":
        x["profile"] = dense(4000)
    elif name == "10-returns":
        # The long comparison is costlier than taking the "damaged" branch.
        for r in x["returns"]:
            r["reason"] = "x" * 58
    return x


def run(compare=False):
    assert len(CASES) == 14
    rows = []
    for name in CASES:
        src, schema, sample, expected = load({"case": name})
        large = stress(name, schema)
        static, _ = check(src, schema, work=True)
        n = static["workBound"]
        # A quota decision covers the complete contract, even for a tiny sample.
        rejected, blocked = check(src, schema, inputs=[sample], work_limit=n - 1)
        assert not rejected["admitted"] and not blocked and not rejected["actualWork"]
        reqs = [sample, large]
        result, payloads = check(src, schema, static["bound"], reqs, work_limit=n)
        assert result["admitted"] and result["workFormula"] == static["workFormula"]
        assert decode(payloads[0]) == expected
        for x, payload, actual in zip(reqs, payloads, result["actualWork"], strict=True):
            assert 0 < actual <= n and len(payload) <= static["bound"], name
            if compare:
                compare_native(src, schema, x, payload)
        rows.append((name, result))
        if name == "04-stock":
            cached = (EXAMPLES/name/"cached.nfj").read_text()
            alt, out = check(cached, schema, inputs=reqs, work=True)
            assert out == payloads and alt["actualWork"][1] == alt["workBound"] == 11439
            assert n == result["actualWork"][1] == 271587
            if compare:
                for x, payload in zip(reqs, out, strict=True):
                    compare_native(cached, schema, x, payload)
    return rows


def markdown(rows):
    yield "# Execution costs for all fourteen transformations"
    yield ""
    yield ("Each bound comes from the transformation and its schema alone. The two measured "
           "columns use the same certified evaluator, with the example input and a larger test "
           "input. All three columns use [work units](README.md#execution-cost). "
           "The final column asks whether any tested input attained the bound.")
    yield ""
    yield "| Transformation | Sample | Stress test | Proved upper bound | Attained |"
    yield "|---|---:|---:|---:|:---:|"
    for name, r in rows:
        a, b = r["actualWork"]
        n = r["workBound"]
        yield (f"| [{name}](examples/{name}/transform.nfj) | {a:,} | {b:,} | {n:,} "
               f"| {'Yes' if n in (a,b) else '—'} |")
    yield ""
    yield "## Moving a lookup out of a loop"
    yield ""
    yield ("In [stock](examples/04-stock/transform.nfj), each callback contains a reference "
           "to the entire input, including all stock rows. Substitution and evaluation revisit "
           "that value. With a cap of n rows the inferred formula simplifies to "
           "`18n² + 103n + 27`. The [alternative](examples/04-stock/cached.nfj) "
           "binds the warehouse once before the loop. Its formula is `95n + 39`.")
    yield ""
    yield ("At 120 rows the measured charges reach the respective bounds of 271,587 and "
           "11,439. A 12,000-unit quota admits the second version. Their output bytes "
           "match on both test inputs. This comparison measures work units only.")
    yield ""
    yield "## Inputs and precision"
    yield ""
    yield ("The [generator](work_demo.py) fills bounded arrays and uses long scalar fields. "
           "Orders, payments and consent use opaque objects with many small entries. "
           "Their schemas cap encoded bytes, so the checker allows more nodes than these "
           "examples contain. Returns combines a worst-case comparison with the more "
           "expensive branch even though those costs can occur on different inputs. "
           "Routing and the gateway exercise missing keys with fallbacks.")
    yield ""
    yield "## Reproduce"
    yield ""
    yield "```bash"
    yield "python3 work_demo.py --compare-native"
    yield "```"
    for name, r in rows:
        d = "examples/" + name
        yield ""
        yield f"### {name}"
        yield ""
        yield f"[Program]({d}/transform.nfj) · [Schema]({d}/schema.json) · [Input]({d}/input.json)"
        yield ""
        yield "The inferred work formula is"
        yield ""
        yield "```text"
        yield r["workExpression"]
        for p, cap in r["workParameters"].items():
            yield f"{p} = {cap:,}"
        yield "```"
        yield ""
        yield "```bash"
        yield f"d={d}"
        yield (f'python3 size.py "$d/transform.nfj" "$d/schema.json" --work-limit {r["workBound"]} '
               '--input "$d/input.json"')
        yield "```"


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--markdown", action="store_true")
    ap.add_argument("--compare-native", action="store_true")
    args = ap.parse_args()
    results = run(args.compare_native)
    if args.markdown:
        print("\n".join(markdown(results)))
    else:
        print(f"{'Transformation':23} {'Sample':>11} {'Stress':>11} {'Bound':>11}")
        for name, r in results:
            a, b = r["actualWork"]
            print(f"{name:23} {a:11,} {b:11,} {r['workBound']:11,}")
        print("14 certified transformations. All exact quotas passed and one-unit reductions refused.")
        if args.compare_native:
            print("30 byte-for-byte comparisons with the original CLI passed, including cached stock.")
