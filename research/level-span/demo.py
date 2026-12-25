"""Check the lower bounds on small examples without constructing large towers."""
from pathlib import Path
import subprocess

from span import ROOT, nf, span


def witness(h: int) -> str:
    """One Fold, with one more TWICE per extra level above 4."""
    if h < 2:
        raise ValueError("the family starts at 2")
    if h == 2:
        return '<<Fold> {[$a,i]: [$a,$a]}> [0, INPUT]'
    seed = "DUP" if h == 3 else "TWICE"
    lines = [
        'DUP = {$x: [$x,$x]};',
        'TWICE = {$f: {$x: <$f> <$f> $x}};',
        'F = <<Fold> {[$f,i]: <TWICE> $f}> [' + seed + ', INPUT];',
    ]
    fn = "F"
    for _ in range(h - 4):
        fn = f"<{fn}> TWICE"
    if h >= 4:
        fn = f"<{fn}> DUP"
    return "\n".join(lines + [f"<{fn}> 0"])


def inline_witness(h: int) -> str:
    """Write Witness.term (h - 2) directly, with no global definitions."""
    if h < 2:
        raise ValueError("the family starts at 2")
    if h == 2:
        return '<<Fold> {[$a,$i]: [$a,$a]}> [0, INPUT]'
    dup = '{$x: [$x,$x]}'
    twice = '{$f: {$x: <$f> <$f> $x}}'
    seed = dup if h == 3 else twice
    fn = '<<Fold> {[$a,$i]: {$x: <$a> <$a> $x}}> [' + seed + ', INPUT]'
    for _ in range(h - 4):
        fn = f"<{fn}> {twice}"
    if h >= 4:
        fn = f"<{fn}> {dup}"
    return f"<{fn}> 0"


def tower(height: int, x: int) -> int:
    for _ in range(height):
        if x > 16:
            raise ValueError("demo limited to 65,536 leaves")
        x = 2**x
    return x


def check(h: int, n: int, native: Path | None = None) -> int:
    leaves = tower(h-1, n)
    expected = "0"
    for _ in range(leaves.bit_length()-1):
        expected = f"[{expected}, {expected}]"
    for generate in (witness, inline_witness):
        program = generate(h)
        if span(program) != h or program.count("Fold") != 1:
            raise AssertionError(program)
        src = f"INPUT = {[0]*n};\n{program}"
        result = nf.fmt(nf.run(src))
        if result != expected:
            raise AssertionError((h, n, "Python"))
        if native is not None:
            out = subprocess.check_output([native, "-e", src], text=True, timeout=20)
            if out.strip() != expected:
                raise AssertionError((h, n, "native"))
    return leaves


if __name__ == "__main__":
    import argparse
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--native", action="store_true", help="also check the built native/nfj")
    args = cli.parse_args()
    print("span  items  leaves")
    for height, largest in [(2, 4), (3, 4), (4, 2), (5, 1)]:
        for items in range(largest + 1):
            num = check(height, items, ROOT / "native/nfj" if args.native else None)
            print(f"{height:4} {items:6} {num:7,}")
