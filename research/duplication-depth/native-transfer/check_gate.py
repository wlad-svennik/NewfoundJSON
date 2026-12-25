"""Integration checks for the executable transfer theorem, including bad proposals."""
from pathlib import Path
import json
import sys
import subprocess
from checked import HERE, nf, propose, run_batch
import depth


def check_cli(binary):
    six = 'DUP = {$x: [$x, $x]}; ' + '<DUP> '*6 + '0'
    seven = six[:-1] + '<DUP> 0'
    for args, expected in [
        ([HERE.parent / "examples/four.nfj"], 0),
        (["-e", six], 0), (["-e", seven], 1),
        (["-d", "7", "-e", seven], 0), (["--depth", "0", "-e", "1"], 0),
        (["-d", "0", "-e", six], 1), (["-d", "-1", "-e", "1"], 2),
        (["-d"], 2), (["-e"], 2),
        (["--infer", "-e", seven], 1),
        (["--infer", "-d", "2", HERE.parent / "examples/four.nfj"], 1),
        (["--infer", "-e", "["], 1), (["--infer"], 2), (["--infer", "-d", "-1", "-e", six], 2),
    ]:
        result = subprocess.run([binary, *args], capture_output=True, text=True)
        if result.returncode != expected or (
                expected == 1 and "Rejected by the Lean checker" not in result.stderr):
            raise AssertionError((args, expected, result.returncode, result.stderr))
    for args, minimum in [
        ([HERE.parent / "examples/four.nfj"], 3),
        (["-e", "1/0"], 0), (["-d", "0", "-e", "1"], 0),
        (["-e", "let x=1 in [x,x]"], 1),
        (["--depth", "7", "-e", seven], 7),
    ]:
        result = subprocess.check_output([binary, "--infer", *args], text=True)
        if result != f"{minimum}\n":
            raise AssertionError((args, minimum, result))
    result = subprocess.check_output([binary, "-d", "7", "--infer", "-e", seven], text=True)
    if result != "7\n":
        raise AssertionError(result)
    print("Native file, expression, depth limits and malformed arguments passed.")


def check(build):
    if not (build / "nfj-depth").is_file():
        raise RuntimeError("Build the compiled checker with verify.sh --keep")
    check_cli(build / "nfj-depth")
    repo = depth.REPO
    four = (HERE.parent / "examples/four.nfj").read_text()
    sources = json.loads((repo / "native/programs.json").read_text())
    sources += [four, (HERE.parent / "examples/grid.nfj").read_text(),
                (repo / "examples/failover.nfj").read_text(),
                (repo / "examples/overlay.nfj").read_text(),
                "AT1={$f:{<$f> 1}}; <AT1> {n:n+1}",
                "let x=3; x=x+1 in x", "let [x,[y,z]]=[1,[2,3]] in [x,y,z]",
                "let x=2; x=x*x; x=x*x; x=x*x in x", "<3> 4", "1/0",
                '<<Map> {x: <<Map> {y:x}> [0,0]}> [0,0]',
                'A=1; B=<Map> {y:A}; <B> [0,1]',
                'M={"k":{"a":0}} <Merge> {"k":{"cb":{y:[y,y]}}}; <<<M> "k"> "cb"> 4',
                'let x= -' + '9'*200 + ' in x*x',
                '"𝄞🍕β"','"é"*2',r'["a\nb","\u0000","\""]',
                '1/3','0.1+0.2', '5e-324', '1e300 * 1e300',
                '"🂡"*0', '{"é":"' + '🚀'*2000 + '"}']
    for sep in ('\r','\r\n','\n'):
        sources.append('--'+sep+'{z:\n'+'<{$x:[$x,$x]}>'*8+'0\n--'+sep+'}\n')
    valid = [propose(s, depth.check(s, 6)) for s in sources]
    invalid = [None, {}, dict(valid[0], text='['), dict(propose('1',0), text='[1]'),
               dict(propose('{x:x}',0), text='<{x:x}> 1'),
               dict(propose('{"a":1,"b":2}',0), keys=['b','a']),
               dict(propose(four,3), depth=0)]
    bad = propose(four,3)
    bad["evidence"]["answers"].clear()
    invalid.append(bad)
    bad = propose('1',0)
    bad['source']['atom']['bits'] = 1000000
    invalid.append(bad)
    # A literal of the same class can change. Evaluation must use the native payload.
    changed = dict(propose('1',0), text='7')
    replies = run_batch(valid + invalid + [changed], build)
    failures = []
    for s, answer in zip(sources, replies[:len(valid)], strict=True):
        try:
            expected = {"value": nf.fmt(nf.run(s))}
        except nf.NewfoundJSONErr:
            expected = "error"
        if (expected == "error" and "error" not in answer) or (
                expected != "error" and answer != expected):
            failures.append((s[:90],str(expected)[:100],str(answer)[:100]))
    for i, answer in enumerate(replies[len(valid):-1]):
        if answer != {"rejected": True}:
            failures.append(("accepted invalid proposal", i, str(answer)[:100]))
    if replies[-1] != {"value": "7"}:
        failures.append(("used wrong payload", replies[-1]))
    if failures:
        raise AssertionError(failures)
    print(f"{len(valid)} checked runs matched, {len(invalid)} invalid requests rejected, "
          "native payload substitution passed.")

    rejected = [[6, "Filter"], [6, "F=Filter; <<F> Not> [false]"],
                [6, "Fold"], [6, "F=Fold; <<F> {[a,x]:[a,a]}> [0,[1,2]]"],
                [2, four], [0, "<<Map> {x:x}> [1,2]"], [0, "let x=1 in [x,x]"],
                [1, "["], [3, "badname"], [1, "<{$x:[$x,$x]}> <{$x:[$x,$x]}> 0"]]
    pairs = [[v["depth"],s] for v,s in zip(valid,sources,strict=True)]
    result = run_batch(pairs+rejected, build, lean_generator=True)
    expect = replies[:len(valid)] + [{"rejected":True}]*len(rejected)
    errors = [(i,(pairs+rejected)[i][1][:70],str(x)[:90],str(y)[:90])
              for i,(x,y) in enumerate(zip(result,expect,strict=True)) if x != y]
    if errors:
        raise AssertionError(errors)
    # Check that the two fallback drivers still agree with the executable.
    sub = [valid[0], valid[-2], invalid[0], invalid[-1], changed]
    if run_batch(sub, build, interpreted=True) != run_batch(sub, build):
        raise AssertionError("fallback certificate replay")
    replay_count = len(sub)
    sub = [[3, four], [1, "<<Map> {x:x}> [0,1]"], *rejected]
    if run_batch(sub, build, lean_generator=True, interpreted=True) != run_batch(
            sub, build, lean_generator=True):
        raise AssertionError("fallback generation")
    print(f"Compiled and interpreted drivers agree on {replay_count + len(sub)} targeted cases.")
    def stream(flag, lines):
        data = "".join(json.dumps(item, ensure_ascii=False) + "\n" for item in lines)
        out = subprocess.check_output([str(build / "nfj-depth"), flag], input=data.encode("utf-8"))
        return [json.loads(line) for line in out.splitlines()]

    if stream("--stream", pairs + rejected) != result:
        raise AssertionError("streaming execution")
    # A certified expression can fail when evaluated. Never evaluate in check-only mode.
    items = [[3, four], [2, four], [0, "1/0"], [0, "1+"], [1, "let a=3 in [a,a]"]]
    if stream("--check-stream", items) != [{"certified": b} for b in [True,False,True,False,True]]:
        raise AssertionError("streaming certification")
    # The exhaustive comparison is a test oracle only. Each --infer-stream
    # response uses one bounded generation and validation.
    programs = sources + ["[", "badname", 'DUP = {$x: [$x, $x]}; ' + '<DUP> '*7 + '0']
    sweep = [[d, s] for s in programs for d in range(7)]
    decisions = stream("--check-stream", sweep)
    predictions = stream("--infer-stream", sweep)
    for i, s in enumerate(programs):
        row = decisions[7*i:7*i+7]
        k = next((j for j, answer in enumerate(row) if answer == {"certified": True}), 7)
        for d, decision in enumerate(row):
            expected = {"minimum": k} if k <= d else {"rejected": True}
            if decision != {"certified": k <= d} or predictions[7*i+d] != expected:
                raise AssertionError((s[:90], d, k, decision, predictions[7*i+d]))
    if len(decisions) != len(sweep) or len(predictions) != len(sweep):
        raise AssertionError("missing or extra stream results")
    print(f"One-run minima matched {len(sweep)} bounded decisions on {len(programs)} sources.")
    print(f"{len(result)} streaming results and {len(items)} check-only decisions matched.")
    print(f"Lean generator matched {len(pairs)} checked runs and rejected {len(rejected)} negative cases.")


if __name__ == "__main__":
    check(Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else HERE / ".build")
