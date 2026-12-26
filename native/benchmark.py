"""Compare one-shot and persistent processes with the same input and checked output."""
from contextlib import contextmanager
from pathlib import Path
from statistics import median
import platform
import subprocess as sp
import sys
import time

ROOT = Path(__file__).resolve().parent
PY = ROOT.parent
PYCLI = [sys.executable, str(PY/'NewfoundJSON.py')]
LEANCLI = [str(ROOT/'nfj')]
WORKER = """import sys
import NewfoundJSON as p
for line in sys.stdin:
    print(p.fmt(p.run(line)), flush=True)
"""
COMMANDS = [PYCLI, LEANCLI]
WORKERS = [[sys.executable, '-c', WORKER], LEANCLI + ['--batch']]

def cases():
    for name in ['failover','overlay']:
        text = (PY/'examples'/f'{name}.nfj').read_text(encoding='utf-8')
        assert '--' not in text
        yield name, text.replace('\n',' ').encode()+b'\n', 150
    yield 'Church 16', (b'TWO := {$f: {$x: <$f> <$f> $x}}; '
        b'<<<<TWO> TWO> TWO> {x: x+1}> 0\n'), 200
    yield 'Map 1000', ('<<Map> {x:x*x+3}> [' + ','.join(map(str,range(1000)))+']\n').encode(), 10
    yield 'Divide 1000', ('<<Map> {x:x/3}> [' + ','.join(map(str,range(1000)))+']\n').encode(), 10
    yield 'Map 10000', ('<<Map> {x:x*x+3}> [' + ','.join(map(str,range(10000)))+']\n').encode(), 2

def oneshot(cmd,src):
    return sp.run(cmd, input=src, stdout=sp.PIPE, cwd=PY, check=True, timeout=30).stdout

@contextmanager
def worker(cmd):
    with sp.Popen(cmd, stdout=sp.PIPE, stdin=sp.PIPE, cwd=PY) as p:
        try:
            yield p
        finally:
            p.stdin.close()
            p.wait(timeout=10)
            if p.returncode != 0:
                raise RuntimeError(f'{cmd} exited with {p.returncode}')

def query(proc,src):
    proc.stdin.write(src)
    proc.stdin.flush()
    return proc.stdout.readline()

def measure(commands, call, src, expected, rounds, reps):
    samples=[[],[]]
    for i in range(rounds):
        for k in (i%2,1-i%2):
            start=time.perf_counter_ns()
            for _ in range(reps):
                result=call(commands[k],src)
                if result!=expected:
                    raise ValueError(f'output mismatch with {commands[k]}')
            samples[k].append((time.perf_counter_ns()-start)/1e6/reps)
    return [median(v) for v in samples]

def main():
    print(f'{platform.system()} {platform.machine()}, Python {platform.python_version()}')
    print('Medians of seven alternating rounds, milliseconds per complete request.')
    print('One-shot includes interpreter startup. Persistent uses a prewarmed process per language.')
    print('Both read the same line, parse, check, evaluate, format and write the full result.')
    print('All outputs are compared byte for byte. Times include pipe I/O.')
    print(f'{"Program":<13} {"Mode":<11} {"Reps":>5} {"Python ms":>10} {"Lean ms":>10} {"Speedup":>9}')
    for name,src,reps in cases():
        expected=oneshot(PYCLI,src)
        if oneshot(LEANCLI,src)!=expected:
            raise ValueError('initial results differ')
        for mode,repeat in [('one-shot',1),('persistent',reps)]:
            if mode=='one-shot':
                x,y=measure(COMMANDS,oneshot,src,expected,7,repeat)
            else:
                with worker(WORKERS[0]) as a, worker(WORKERS[1]) as b:
                    if query(a,src)!=expected or query(b,src)!=expected:
                        raise ValueError('worker results differ')
                    x,y=measure([a,b],query,src,expected,7,repeat)
            print(f'{name:<13} {mode:<11} {repeat:>5} {x:>10.4f} {y:>10.4f} {x/y:>8.1f}x', flush=True)
if __name__=='__main__':
    main()
