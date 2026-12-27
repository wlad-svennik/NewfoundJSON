"""Compare the Python span algorithm with Lean on accepted program trees."""
import json
import os
from pathlib import Path
import subprocess
import tempfile

from demo import block_witness, inline_witness, witness
from span import ROOT, nf, span


def corpus():
    yield from json.loads((ROOT / "native/programs.json").read_text(encoding="utf-8"))
    for folder in (ROOT / "examples", ROOT / "research/output-size/examples"):
        for path in sorted(folder.rglob("*.nfj")):
            yield path.read_text(encoding="utf-8")
    yield "INPUT == []"
    yield "<Flatten> [[], [1,1], [[2],3], []]"
    yield "A := <Flatten> [[[1]],[[2],[3]]]; <Flatten> A"
    yield "INPUT := [0,0,0]; <Flatten> <<Map> {x: <<Map> {y: 0}> INPUT}> INPUT"
    yield '<Join> [",", <Keys> INPUT]'
    yield '<Join> ["-", <Keys> <Merge> [INPUT, {"b":0}]]'
    yield '<Join> [<Join> ["", INPUT], INPUT]'
    for height in range(2, 31):
        yield witness(height)
        yield inline_witness(height)
        yield block_witness(height)
    yield "A0:={$x:$x};" + "".join(
        f"A{i+1}:=<A{i}> A{i};" for i in range(70)) + "A70"


def main():
    accepted = []
    skipped = 0
    for src in corpus():
        try:
            accepted.append((src, span(src)))
        except nf.NewfoundJSONErr:
            skipped += 1
    with tempfile.TemporaryDirectory() as d:
        files = []
        for i, (src, _) in enumerate(accepted):
            file = Path(d) / f"{i}.nfj"
            file.write_text(src, encoding="utf-8")
            files.append(str(file))
        env = dict(os.environ, LEAN_PATH=str(ROOT / "native/.build"))
        results = subprocess.check_output(
            ["lean", "--trust=0", "-DwarningAsError=true", "--run", "Span.lean", *files],
            text=True, cwd=Path(__file__).parent, env=env)
    for (src, expected), actual in zip(accepted, results.splitlines(), strict=True):
        if expected != int(actual):
            raise AssertionError((src, expected, actual))
    print(f"Python and Lean agree on {len(accepted)} spans. "
          f"Skipped {skipped} sources rejected by the Python front end.")


if __name__ == "__main__":
    main()
