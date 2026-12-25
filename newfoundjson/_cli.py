"""Run the bundled Lean interpreter with the caller's standard streams."""
import subprocess
import sys

from ._checker import NATIVE


def main() -> int:
    return subprocess.call([NATIVE, *sys.argv[1:]])
