"""Generate a proposal, check it against Lean's parse, and run that same parse."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from export import Compiler, Producer, nf, parse


def propose(text, d):
    if d < 0:
        raise ValueError("negative depth")
    a = Producer(parse(text), d)
    compiler = Compiler(a)
    a.run()
    return dict(text=text, keys=list(compiler.key), source=compiler.source,
                depth=d, evidence=compiler.evidence(d))


def run_batch(items, build=HERE / ".build", *, lean_generator=False, interpreted=False):
    build = build.resolve()
    runner, variable = (
        ("GenRunner.lean", "NFJ_GEN_INPUT") if lean_generator else
        ("Runner.lean", "NFJ_REQUESTS")
    )
    binary = build / "nfj-depth"
    native = binary.is_file() and not interpreted
    if not native and not (build / "FastPath.olean").is_file():
        raise RuntimeError("run bash research/duplication-depth/native-transfer/verify.sh --keep first")
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "input.jsonl"
        # Keep supplementary Unicode characters as UTF-8 in the outer JSON envelope.
        lines = (json.dumps(x, ensure_ascii=False, separators=(",", ":")) for x in items)
        path.write_bytes("".join(line + "\n" for line in lines).encode("utf-8"))
        command = ([str(binary), "--source" if lean_generator else "--certificates", str(path)]
                   if native else ["lean", "--trust=0", "-DwarningAsError=true", str(HERE / runner)])
        result = subprocess.run(command,
            cwd=build, env=dict(os.environ, LEAN_PATH=str(build), **{variable: str(path)}),
            capture_output=True)
    lines = result.stdout.splitlines()
    if result.returncode or result.stderr or len(lines) != len(items):
        raise RuntimeError(f"Lean failed ({result.returncode}) "
                           f"{result.stderr[:300]!r} {result.stdout[:300]!r}")
    return [json.loads(line) for line in lines]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("-d", "--depth", type=int, required=True)
    parser.add_argument("--lean", action="store_true",
                        help="generate the certificate in Lean from the native parse")
    parser.add_argument("-e", "--expr")
    parser.add_argument("file", nargs="?", type=Path)
    args = parser.parse_args()
    if args.expr is not None and args.file:
        parser.error("choose -e or a file")
    if args.depth < 0:
        parser.error("depth must be nonnegative")
    try:
        text = args.expr
        if text is None:
            data = args.file.read_bytes() if args.file else sys.stdin.buffer.read()
            text = data.decode("utf-8")
        if args.lean:
            answer, = run_batch([[args.depth, text]], lean_generator=True)
        else:
            answer, = run_batch([propose(text, args.depth)])
        if "value" in answer:
            print(answer["value"])
        elif "error" in answer:
            sys.exit("NewfoundJSON: " + answer["error"])
        else:
            sys.exit("Rejected by the Lean checker")
    except (nf.NewfoundJSONErr, ValueError, RuntimeError, OSError) as exc:
        sys.exit("Certification failed: " + str(exc))


if __name__ == "__main__":
    main()
