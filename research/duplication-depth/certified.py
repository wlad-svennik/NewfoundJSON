#!/usr/bin/env python3
"""Run inference and require the independent Lean checker to accept."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
from export import request, dump, nf, depth

ROOT = Path(__file__).resolve().parent


def replay(items):
    """Check a batch of proposed invariants. One result per input."""
    if not (ROOT/'Replay.olean').is_file():
        raise RuntimeError('run bash build.sh in the proof directory first')
    data = ''.join(dump(item)+'\n' for item in items)
    run = subprocess.run(['lean', '--run', 'Main.lean'], cwd=ROOT,
                         env=dict(os.environ, LEAN_PATH=str(ROOT)),
                         input=data, text=True, capture_output=True)
    lines = run.stdout.splitlines()
    if (run.returncode not in [0,1] or run.stderr or len(lines)!=len(items)
            or any(not (s=='REJECTED' or s.startswith('VERIFIED d=')) for s in lines)
            or bool(run.returncode) != ('REJECTED' in lines)):
        raise RuntimeError(f'Lean replay failure (exit {run.returncode}): '
                           f'{run.stderr[:300]} {run.stdout[:300]}')
    return lines


def certify(src, d):
    item = request(src, d)
    line, = replay([item])
    if not line.startswith(f'VERIFIED d={d} size='):
        raise depth.DepthError('Lean did not accept the proposed invariant')
    return line


if __name__ == '__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('-d','--depth',type=int,required=True)
    p.add_argument('-e','--expr')
    p.add_argument('file',nargs='?',type=Path)
    a=p.parse_args()
    if a.expr is not None and a.file: p.error('choose -e or a file')
    try:
        src=a.expr if a.expr is not None else (a.file.read_text() if a.file else sys.stdin.read())
        print(certify(src,a.depth))
    except (nf.NewfoundJSONErr,ValueError,RuntimeError,OSError) as exc:
        sys.exit('NOT CERTIFIED: '+str(exc))
