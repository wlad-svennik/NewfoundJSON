"""Transport and console entry point for the Lean duplication-depth checker."""
import json
import os
from pathlib import Path
import subprocess
import sys

from ._checker import decode, natural

_package = Path(__file__).resolve().parent
if (_package / "bin").is_dir():
    BINARY = _package / "bin" / "nfj-depth"
else:
    BINARY = (_package.parent / "research" / "duplication-depth" /
              "native-transfer" / ".build" / "nfj-depth")


def request(program: str, max_depth: int, *, infer: bool) -> dict:
    """Send one complete source, including newlines, without using argv."""
    if not isinstance(program, str):
        raise TypeError("program must be a string")
    natural(max_depth, "max_depth")
    mode = "--infer-stream" if infer else "--stream"
    line = json.dumps([max_depth, program], ensure_ascii=False).encode() + b"\n"
    result = subprocess.run([BINARY, mode], input=line, capture_output=True)
    if result.returncode:
        message = result.stderr.decode(errors="replace").strip()
        raise RuntimeError(message or f"nfj-depth exited with {result.returncode}")
    try:
        reply = decode(result.stdout)
    except ValueError as exc:
        raise RuntimeError("invalid nfj-depth response") from exc
    if not isinstance(reply, dict) or len(reply) != 1:
        raise RuntimeError("invalid nfj-depth response")
    return reply


def main():
    """Forward the complete CLI, including stream modes and exit status."""
    os.execv(BINARY, [str(BINARY), *sys.argv[1:]])
