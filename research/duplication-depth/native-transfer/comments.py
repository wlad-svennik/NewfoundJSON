"""Regression test for the file/command-line comment discrepancy."""
from pathlib import Path
from subprocess import check_output
from tempfile import TemporaryDirectory
import sys

depth = Path(__file__).resolve().parent.parent
root = depth.parents[1]
sys.path.insert(0, str(depth))
from certified import replay, request
from export import nf

def check():
    items = []
    with TemporaryDirectory() as tmp:
        file = Path(tmp) / "comments.nfj"
        for n in range(65):
            chain = "<{$x:[$x,$x]}>" * n + "0"
            baseline = request("{z:" + chain + "}", 0)
            for sep in ("\r", "\r\n", "\n"):
                raw = f"--{sep}{{z:\n{chain}\n--{sep}}}\n"
                file.write_bytes(raw.encode("ascii"))
                normalized = file.read_text(encoding="ascii")
                item = request(normalized, 0)
                if item != baseline or request(raw, 0) != baseline:
                    raise AssertionError(("different checker inputs", n, sep))
                items.append(item)
                if n in (0, 1, 3, 6, 10, 15):
                    expected = (nf.fmt(nf.run(raw)) + "\n").encode("ascii")
                    if not expected.startswith(b"{z: "):
                        raise AssertionError(("expected a dormant lambda", n, sep))
                    for cmd in ([root / "native/nfj", file],
                                [root / "native/nfj", "-e", raw],
                                [sys.executable, root / "NewfoundJSON.py", file]):
                        if check_output(cmd, timeout=30) != expected:
                            raise AssertionError(("different evaluator outputs", n, sep))
    for i, line in enumerate(replay(items)):
        if line != f"VERIFIED d=0 size={9*(i//3)+4}":
            raise AssertionError((i, line))
    print("195 depth-zero certificates accepted. All 54 CLI checks returned the dormant lambda.")

if __name__ == "__main__":
    check()
