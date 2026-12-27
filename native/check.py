"""Run the Python suite and compare its non-sandbox cases with the native CLI."""
import json
from pathlib import Path
import random
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent))
import NewfoundJSON as py

def native(source, check=False):
    args = [ROOT/'nfj'] + (['--check-only'] if check else [])
    proc = subprocess.run(args, input=source, capture_output=True, text=True, timeout=15)
    if proc.returncode == 1 and proc.stderr and not proc.stdout:
        return None
    if proc.returncode:
        raise RuntimeError((source[:120],proc.returncode,proc.stderr))
    return proc.stdout.removesuffix('\n')

def compare():
    suite = unittest.defaultTestLoader.discover(str(ROOT.parent/'tests'))
    original = py.run
    cases = {}
    def collect(src, *args, **kw):
        if not args and not kw.get("budget") and not kw.get("sandbox") and not kw.get("tabs"):
            cases[src,kw.get('check_only',False)] = None
        return original(src,*args,**kw)
    py.run = collect
    try:
        if not unittest.TextTestRunner().run(suite).wasSuccessful():
            raise RuntimeError('upstream tests failed')
    finally:
        py.run = original
    for src in json.loads((ROOT/'programs.json').read_text()):
        cases[src,False] = None
    extras = [
      r'["\ud83d\udc0d","𝄞","\t\b\u0000\f","🍕"]', '1/3', '1.0 == 1',
      '0.1+0.2','1 + 2.3e-5','8e200 / 2e-50','1e-320','1e-400','1e400',
      '1e300 * 1e300','1.7976931348623157e308', '5e-324', '1e-3 * 0.0',
      '"London" <LT> "Paris"', '0 - 2*3', '1/(-2)', '1/(-0.0)', '0/-2',
      'G:=1; {x:G}', 'ID:={$x:$x}; <ID> [null,0.125,true]', '<{x:x}> 4',
      'F:={n:n+1}; G:={n:n+1}; {a:<F> a} == {a:<G> a}',
      'I:=If; <I> [true, 3, 1/0]', '<Map> 12','<Merge> [{"k":1},{"k":2}]',
      r'<Keys> {"b":1,"a":2,"\u0062":3,k:1/0}',
      r'<Keys> {"\ud800\udc00":1,"\udbff\udfff":2,"\\udfff":3}',
      r'<Join> ["\ud800",["a","b"]]', r'<Keys> {"\udc00":0}',
      '<Join> [" → ", <Keys> {"α":0, "🥝":1}]',
      'K:=Keys; J:=Join; Keys:=7; Join:=8; [<J> ["", <K> {"a":0}], Keys, Join]',
      '<Keys> []', '<Join> [",", [true]]',
      '<Join> ["/", [' + ','.join('"k"' for _ in range(1000)) + ']]',
      '<Keys> {' + ','.join(f'"k{i%97}":{i}' for i in range(1000)) + '}',
      '<<Map> {n:n*n+1}> [' + ','.join(map(str, range(1000))) + ']',
      'A := [true,false]; <And> A', '10 <LE> 5', '3 <GT> 2', '2 <GE> 2',
      '<<{$f: {z: <$f> {y:y}}}> {x:x}> null', 'X := 3; X := 4; X',
      '<{"k":1,"k":2}> "k"', '3 <{[a,b]:a*b}> 7', '<{[x,y]:x}> [1]',
      '<<Map> {x: {"value": x}}> []', '<{[a,[b,c]]: c}> [1,[2,3]]'
    ]
    for src in extras:
        cases[src,False] = None
    rng=random.Random(2001)
    for _ in range(10):
        expressions = []
        for _ in range(60):
            a,b = rng.randint(-10**15,10**15),rng.randint(1,10**15)
            op = rng.choice(['+', '-', '*', '/', '==', '!=', '<LT>', '<GE>'])
            expressions.append(f'{a}e{rng.randint(-90,90)} {op} {b}e{rng.randint(-90,90)}')
        cases['['+', '.join(expressions)+']',False]=None
    failed=0
    success=0
    checks=0
    for src,check in cases:
        try:
            value=py.run(src,check_only=check)
            expected='OK' if check else py.fmt(value)
        except py.NewfoundJSONErr:
            expected=None
        got=native(src,check)
        if got != expected:
            failed+=1
            print("DIVERGENCE",src[:120],"check" if check else "eval")
            print("expected",str(expected)[:150], "got", str(got)[:150])
            if got and expected:
                for a,b in zip(got.split(', '),expected.split(', ')):
                    if a!=b:
                        print("first difference",a,b)
                        break
        elif expected is not None:
            success+=1
            checks+=int(check)
    print(f'{len(cases)-failed}/{len(cases)} matched, {success-checks} values, {checks} successful checks, {len(cases)-success-failed} matched rejections')
    if failed:
        raise SystemExit(1)

if __name__=='__main__':
    compare()
