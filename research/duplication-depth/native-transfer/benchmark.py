"""Time compiled source inference and verification in one warm process."""
import argparse
import json
from pathlib import Path
from statistics import median
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
CASES = {42: 3, 43: 3, 44: 6, 45: 6, 65: 2, 66: 2}


def run(binary, rows, reps, old):
    with TemporaryDirectory() as tmp:
        data = Path(tmp) / "corpus.jsonl"
        data.write_text("".join(json.dumps([i, [d, s]], ensure_ascii=False) + "\n" for i, d, s in rows),
                        encoding="utf-8")
        args = [str(binary), "--baseline" if old else "--benchmark", str(data), str(reps)]
        lines = subprocess.check_output(args, text=True).splitlines()
    output = {}
    for line in lines:
        i, d, a, b = map(int, line.split())
        output.setdefault((i, d), []).append((a, b))
    if set(output) != {(i, d) for i, d, _ in rows} or any(len(v) != reps for v in output.values()):
        raise ValueError("incomplete benchmark output")
    return output


def report(samples, label):
    print(label)
    print("case depth inference_ms validation_ms combined_ms p95_ms max_ms below_10ms")
    below = p95_below = 0
    for (i, d), rows in samples.items():
        totals = sorted(a + b for a, b in rows)
        med = median(totals)
        p95 = totals[(95 * len(totals) + 99) // 100 - 1]
        below += med < 10_000_000
        p95_below += p95 < 10_000_000
        passes = sum(t < 10_000_000 for t in totals)
        values = [median(t) for t in zip(*rows)] + [med, p95, totals[-1]]
        print(i, d, *(f"{v/1e6:.3f}" for v in values), f"{passes}/{len(rows)}")
    print(f"Under 10 ms at median {below}/{len(samples)}, at p95 {p95_below}/{len(samples)}")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--reps", type=int, default=51)
    cli.add_argument("--baseline-reps", type=int, default=11)
    group = cli.add_mutually_exclusive_group()
    group.add_argument("--all", action="store_true", help="include the remaining corpus at depth 6")
    group.add_argument("--fold", type=int, nargs="+", metavar="LENGTH",
                       help="benchmark Fibonacci at depth 2 for these array lengths")
    cli.add_argument("--binary", type=Path, default=HERE / ".build/nfj-depth")
    args = cli.parse_args()
    if args.reps < 1 or args.baseline_reps < 0:
        cli.error("use a positive repetition count, or 0 to skip the baseline")
    if args.fold:
        if min(args.fold) < 0 or len(set(args.fold)) != len(args.fold):
            cli.error("use distinct nonnegative lengths")
        rows = [(n, 2, "<<Fold> {[[a,b],x]:[b,a+b]}> [[0,1],[" + ",".join(["0"]*n) + "]]")
                for n in args.fold]
        report(run(args.binary.resolve(), rows, args.reps, False),
               "Fibonacci proposal and verification (case = array length)")
        return
    corpus = json.loads((HERE.parents[2] / "native/programs.json").read_text(encoding="utf-8"))
    rows = [(i, d, corpus[i]) for i, d in CASES.items()]
    if args.baseline_reps:
        report(run(args.binary.resolve(), rows, args.baseline_reps, True), "Compiled previous version")
    if args.all:
        rows += [(i, 6, text) for i, text in enumerate(corpus) if i not in CASES]
    report(run(args.binary.resolve(), rows, args.reps, False), "Compiled incremental version")


if __name__ == "__main__":
    main()
