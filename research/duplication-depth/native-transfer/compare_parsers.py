"""Compare the native token streams and ASTs with an earlier Parser.lean.

Run after verify.sh --keep. Supply the old native/Parser.lean as argument.
Only run on a trusted checkout as Lean will compile the supplied source.
"""
from pathlib import Path
import json
import os
import random
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
rng = random.Random(776311)
atoms = ['0','1','-1','3.14','6e20','3e-40','X','x','$a','true','null','false',
         '"alpha"','"\\u0061"','"\\ud83d\\ude80"','"🚀"','"\\t"','[]','{}','let','in','_']
def expr(n):
    if not n or rng.random()<.2:
        return rng.choice(atoms)
    a,b=expr(n-1),expr(n-1)
    op=rng.choice(['+','-','*','/','==','!=','<And>', '<GT>','<Merge>','<If>','<x>'])
    return rng.choice([f'<{a}> {b}',f'[{a},{b}]',f'{{"k":{a},"z":{b}}}',
                       f'{{"x":{a},x:{b}}}',f'{a} {op} {b}',f'let x={a}; y={b} in [y,x]',
                       f'{{[x,[$a,z]]: [{a},{b}]}}',f'({a})',f'-({b})',
                       f'{a}--note\r\n{op} {b}'])

def inputs():
    yield from json.loads((here.parents[2]/'native/programs.json').read_text())
    for _ in range(2500):
        x=expr(3)
        if rng.randrange(5)==0:
            x='X='+expr(2)+';Y=X;'+x
        yield x
        j=rng.randrange(len(x)+1)
        yield x[:j]+rng.choice([';',',','"','[',']','--\r','--\n','=','!','+','<','\\','0','Ħ',''])+x[j+1:]
    for _ in range(5000):
        yield ''.join(rng.choices('012eE+-*/<=>:;\n\r\t[]"\\ .,{}$afX_É🚀¡',k=rng.randrange(32)))

probe=r'''
open Lean in
def runComparison : IO Unit := do
  let some path ← IO.getEnv "NFJ_CASES" | throw (IO.userError "missing input")
  let mut ok := 0
  let mut count := 0
  for line in (← IO.FS.lines path) do
    let .ok (.str s) := Json.parse line | throw (IO.userError line)
    unless (Previous.Text.lex s).toOption == (Native.Text.lex s).toOption do
      throw (IO.userError s!"lexer discrepancy on {line}")
    let a := (Previous.Text.parse s).toOption
    let b := (Native.Text.parse s).toOption
    unless a == b do throw (IO.userError s!"parser discrepancy on {line}")
    if a.isSome then ok := ok + 1
    count := count + 1
  IO.println s!"Matched {count} tokenization and parse outcomes, {ok} equal successful syntax trees."
#eval runComparison
'''

def main(old):
    src=Path(old).read_text()
    if src.startswith("import Lexer\n"):
        # The previous release split the lexer and parser into two modules.
        src=Path(old).with_name("Lexer.lean").read_text()+"\n"+src.removeprefix("import Lexer\n")
    src=src.replace("namespace Native.Text","namespace Previous.Text").replace("end Native.Text","end Previous.Text")
    with tempfile.TemporaryDirectory() as work:
        path=Path(work)/'cases.jsonl'
        path.write_text(''.join(json.dumps(s,ensure_ascii=False)+'\n' for s in inputs()), encoding='utf8')
        test=Path(work)/'Compare.lean'
        test.write_text('import Parser\nimport Lean\n'+src+probe)
        subprocess.run(['lean','--trust=0',test],cwd=work,
            env=dict(os.environ,LEAN_PATH=str(here/'.build'),NFJ_CASES=str(path)),check=True)

if __name__=='__main__':
    main(sys.argv[1])
