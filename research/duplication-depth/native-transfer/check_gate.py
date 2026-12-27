"""Integration checks for the executable transfer theorem, including bad proposals."""
from itertools import product
from pathlib import Path
import json
import sys
import subprocess
from checked import HERE, nf, propose, run_batch
import depth


def check_cli(binary):
    six = 'DUP := {$x: [$x, $x]}; ' + '<DUP> '*6 + '0'
    seven = six[:-1] + '<DUP> 0'
    for args, expected in [
        ([HERE.parent / "examples/four.nfj"], 0),
        (["-e", six], 0), (["-e", seven], 1),
        (["-d", "7", "-e", seven], 0), (["--depth", "0", "-e", "1"], 0),
        (["-d", "0", "-e", six], 1), (["-d", "-1", "-e", "1"], 2),
        (["-d"], 2), (["-e"], 2),
        (["--infer", "-e", seven], 1),
        (["--infer", "-d", "12", "-e", "<<Fold> {[a,x]:a*a}> [2,[0,0]]"], 1),
        (["--infer", "-d", "2", HERE.parent / "examples/four.nfj"], 1),
        (["--infer", "-e", "["], 1), (["--infer"], 2), (["--infer", "-d", "-1", "-e", six], 2),
    ]:
        result = subprocess.run([binary, *args], capture_output=True, text=True)
        if result.returncode != expected or (
                expected == 1 and "Rejected by the Lean checker" not in result.stderr):
            raise AssertionError((args, expected, result.returncode, result.stderr))
    for args, minimum in [
        ([HERE.parent / "examples/four.nfj"], 3),
        ([depth.REPO / "examples/fibonacci.nfj"], 2),
        (["-e", "<<Fold> {[a,x]:a+a}> [1,[0,0,0]]"], 2),
        (["-e", "1/0"], 0), (["-d", "0", "-e", "1"], 0),
        (["-e", "x:=1; [x,x]"], 1),
        (["-e", "<<Filter> Not> []"], 0),
        (["-e", "<<Fold> {[a,x]:a+x}> [0,[1]]"], 0),
        (["-e", "<<Fold> {[a,x]:a+x}> [0,[1,2,3]]"], 1),
        (["-e", "(s:=0;for row in [[1,2],[3,4]] (for x in row (s=s+x));s)"], 2),
        ([depth.REPO / "examples/paid.nfj"], 1),
        ([depth.REPO / "examples/subtotals.nfj"], 4),
        (["-e", "[x]:=<<Filter> Not> [true,false]; [x,x]"], 2),
        (["--depth", "7", "-e", seven], 7),
    ]:
        result = subprocess.check_output([binary, "--infer", *args], text=True)
        if result != f"{minimum}\n":
            raise AssertionError((args, minimum, result))
    result = subprocess.check_output([binary, "-d", "7", "--infer", "-e", seven], text=True)
    if result != "7\n":
        raise AssertionError(result)
    print("Native file, expression, depth limits and malformed arguments passed.")


def check_filters(build, stream):
    """Check inferred depths and actual survivor order against an independent oracle."""
    cases = []
    for n in range(7):
        for mask in product([False, True], repeat=n):
            rows = [{"ok": keep, "slot": i} for i, keep in enumerate(mask)]
            slots = [i for i, keep in enumerate(mask) if keep]
            src = '<<Map> {x:<x> "slot"}> <<Filter> {x:<x> "ok"}> ' + json.dumps(rows)
            cases.append((src, slots))
            if len(slots) == 1:
                # A different function can reach slot zero for each singleton mask.
                pairs = [f"[{json.dumps(keep)},{{x:x+{i}}}]" for i, keep in enumerate(mask)]
                src = ("[[$flag,$f]]:=<<Filter> {[$yes,$g]:$yes}> [" +
                       ",".join(pairs) + "]; {<$f> 20}")
                cases.append((src, 20 + slots[0]))
            if 1 <= n <= 4:
                for k in (1, 2):
                    cases.append(("<<Filter> Not> " * k + json.dumps(mask),
                                  [False] * mask.count(False)))
    check_generated("filters", cases, build, stream)


def check_folds(build, stream):
    cases = []
    for n in range(8):
        items = list(range(n))
        for seed in (0, 7, -5):
            arg = json.dumps([seed, items])
            nested = seed
            for item in items:
                nested = [nested, item]
            cases.extend([
                ("<<Fold> {[a,x]:a-x}> " + arg, seed - sum(items)),
                ("<<Fold> {[a,x]:[a,x]}> " + arg, nested),
                ("<<Fold> {[a,x]:x+x}> " + arg, 2*items[-1] if items else seed),
                ("<<Fold> {[[s,k],x]:[s+x,k+1]}> " + json.dumps([[seed,0],items]),
                 [seed+sum(items),n]),
            ])
    check_generated("folds", cases, build, stream)

    # Compare both generators with an independent integer recurrence.
    cases = []
    for n in (0, 1, 2, 3, 8, 16):
        for a, b in ((0, 1), (-7, 4), (10**80, 10**81-1)):
            args = json.dumps([[a, b], [0]*n])
            for op in ("+", "-"):
                u, v = a, b
                for _ in range(n):
                    u, v = v, u+v if op == "+" else u-v
                cases.append(("<<Fold> {[[a,b],x]:[b,a" + op + "b]}> " + args, [u, v]))
    check_generated("additive recurrences", cases, build, stream)

    cases = []
    for n in (0, 1, 2, 8, 16, 64):
        xs = [-3, 4, -2, 5] * (n//4) + [-3, 4][:n%4]
        for seed in (1, -7, 10**80):
            a, b, acc = seed, 1, seed
            for x in xs:
                a, b, acc = b, a+b*2, acc*x+1
            cases.extend([
                ("<<Fold> {[[a,b],x]:[b,a+b*2]}> " + json.dumps([[seed,1],xs]), [a,b]),
                ("<<Fold> {[a,x]:a*x+1}> " + json.dumps([seed,xs]), acc),
            ])
    check_generated("mixed arithmetic recurrences", cases, build, stream)

    cases = []
    for xs in ([], [-1], [0, 1], [-7, 1, -1, 3], [10**45, -10**30], [3, -6]*32):
        for seed in (-7, 0, 10**80):
            args = json.dumps([seed, xs])
            for body, factor in (("a*(x+1)+1", lambda x: x+1),
                                 ("(x-2)*a+1", lambda x: x-2),
                                 ("a*((x+1)*(x-1))+1", lambda x: (x+1)*(x-1)),
                                 ("k:=x*x+1; a*k+1", lambda x: x*x+1)):
                acc = seed
                for x in xs:
                    acc = acc*factor(x)+1
                cases.append(("<<Fold> {[a,x]:" + body + "}> " + args, acc))
    check_generated("independent factors", cases, build, stream)

    # A homogeneous input needs more rows, but just one callback history.
    cases = []
    counts = set()
    for n in (2, 128, 256, 1024):
        a, b = 0, 1
        for _ in range(n):
            a, b = b, a+b
        src = "<<Fold> {[[a,b],x]:[b,a+b]}> " + json.dumps([[0,1],[0]*n])
        ev = propose(src, 2)["evidence"]
        counts.add((len(ev["answers"]), len(ev["copies"])))
        cases.append((src, [a,b]))
    if len(counts) != 1:
        raise AssertionError(f"Fold callback tables grew with array length: {counts}")
    check_generated("shared Fold histories", cases, build, stream)


def check_generated(label, cases, build, stream):
    inputs = [[depth.check(s, 6), s] for s, _ in cases]
    predicted = stream("--infer-stream", [[6, s] for _, s in inputs])
    generated = stream("--stream", inputs)
    external = run_batch([propose(s, d) for d, s in inputs], build)
    for (s, value), (d, _), pred, got, other in zip(
            cases, inputs, predicted, generated, external, strict=True):
        if pred != {"minimum": d} or got != other or json.loads(got["value"]) != value:
            raise AssertionError((s, d, value, pred, got, other))
    lower = [[d-1, s] for d, s in inputs if d]
    if stream("--check-stream", lower) != [{"certified": False}] * len(lower):
        raise AssertionError(f"{label} accepted below the inferred minimum")
    print(f"{len(cases)} generated {label} matched both producers and expected outputs, "
          f"{len(lower)} lower depth limits rejected.")


def check(build):
    if not (build / "nfj-depth").is_file():
        raise RuntimeError("Build the compiled checker with verify.sh --keep")
    check_cli(build / "nfj-depth")
    repo = depth.REPO
    four = (HERE.parent / "examples/four.nfj").read_text()
    sources = json.loads((repo / "native/programs.json").read_text())
    moved = "[[$flag,$f]]:=<<Filter> {[$yes,$g]:$yes}> [[false,{x:x}],[true,"
    folded = "<<Fold> {[a,x]:a+x}> [0,[1,2]]"
    sources += [
                (repo / "examples/subtotals.nfj").read_text(),
                (repo / "examples/fibonacci.nfj").read_text(),
                "<<Fold> {[[a,b],x]:[b,a-b]}> [[0,1],[0,0]]",
                "<<Fold> {[a,x]:y:=a; y+y}> [1,[0,0]]",
                "<<Fold> {[a,x]:a+a}> [2,[0,0]]",
                "(6/2)*(8/4)",
                "<<Fold> {[a,x]:a*x+1}> [2,[1,2,3,4+5]]",
                "<<Fold> {[[a,b],x]:[b,a+b*(x+1)]}> [[0,1],[3,4]]",
                "<<Fold> {[a,x]:[y,k]:=[a,x+1]; y*k+1}> [2,[3,4]]",
                "<<Fold> {[a,x]:a:=x+1; a*a}> [2,[3,4]]",
                "F:={x:x+1}; <<Fold> {[a,x]:a*(<F> x)+1}> [2,[3,4]]",
                "S:={[a,x]:a*(x+1)+1}; <<Fold> S> [2,[3,4]]",
                "K:=2+3; <<Fold> {[a,x]:a*(x+K)+1}> [2,[3,4]]",
                "(a:=2;for x in [3,4] (a=a*(x+1)+1);a)",
                "M:=2*3; <<Fold> {[a,x]:a+a}> [2,[0,0]]",
                "K:=2*3; 5 * <<Fold> {[a,x]:a*K+x}> [2,[1,2,3]]",
                "S:={v:v*3}; <<Fold> {[a,x]:<S> (a+1)}> [2,[0,0]]",
                "(s:=1;for x in [2,3,4] (s=s*x+1);s)",
                "M:=2/3; <<Fold> {[a,x]:a+a}> [2,[0,0]]",
                "<<Fold> {[a,x]:a*a}> [2,[]]", "<Fold> {[a,x]:a*a}",
                "<<Fold> {[a,x]:a+a}> [-" + "9"*200 + ",[0,0,0,0]]",
                "Fold", "<Fold> {[a,x]:a+x}", folded, "Fold:={x:x+1}; <Fold> 1",
                "F:=Fold; <<F> {[a,x]:a+x}> [0,[1,2,3]]",
                "<<Fold> {[a,x]:a+x}> [0,<<Filter> {x:true}> [1,2]]",
                "SUM:=<Fold> {[s,x]:s+x}; [<SUM> [1,[2,3]],<SUM> [0,[1]]]",
                "<<Fold> {[a,x]:1/0}> [0,[]]", "<<Fold> {[a,x]:1/0}> [0,[1]]",
                "<<Fold> {[[a,b],x]:a}> [0,[1,2]]", "<<Fold> {[a,x]:a+x}> [0,1]",
                "<<Fold> {[a,x]:a:=x; a+a}> [1,[2,3]]",
                "k:=3; k=k*k; <<Fold> {[a,x]:a+k*x}> [0,[1,2]]",
                "<<<Fold> {[$a,$x]:$x}> [{z:z},[{v:v*2},{v:v+3}]]> 10",
                "(n:=0;s:=0;for x in [1,2] ([n,s]=[n+1,s+x]);[n,s])",
                "(s:=0;for row in [[1,2],[3,4]] (for x in row (s=s+x));s)",
                "Filter", "<Filter> Not", "Filter:={x:x+1}; <Filter> 1",
                "F:=Filter; <<F> Not> [false]", (repo / "examples/paid.nfj").read_text(),
                "<<Filter> {x:1/0}> []", "<<Filter> {x:1/0}> [1]", "<<Filter> {x:x}> [0]",
                "<<Filter> Not> [<3> 2]", "a:=[<3> 2]; [a,<<Filter> Not> a]",
                "<<Filter> Not> [true,true]", "<<Filter> {x:x <GT> 0}> [3,0,3,-2,4]",
                '<<Filter> {"a":true,"b":false}> ["a","b"]',
                "[x]:=<<Filter> Not> [true,false]; [x,x]",
                "<<Filter> Not> <<Filter> Not> [true,false]",
                "<<Map> <Filter> Not> [[true,false],[false]]",
                "F:=<Filter> Not; [<F> [false,true],<F> [false]]",
                "k:=3; k=k*k; <<Filter> {x:x <GT> k}> [2,12]",
                moved + "{x:y:=[x,x]; [y,y]}]]; {<$f> 7}",
                moved + "<Filter> Not]]; {<$f> [false,true]}",
                four, (HERE.parent / "examples/grid.nfj").read_text(),
                (repo / "examples/failover.nfj").read_text(),
                (repo / "examples/overlay.nfj").read_text(),
                "AT1:={$f:{<$f> 1}}; <AT1> {n:n+1}",
                "x:=3; x=x+1; x", "[x,[y,z]]:=[1,[2,3]]; [x,y,z]",
                "x:=2; x=x*x; x=x*x; x=x*x; x", "<3> 4", "1/0",
                '<<Map> {x: <<Map> {y:x}> [0,0]}> [0,0]',
                'A:=1; B:=<Map> {y:A}; <B> [0,1]',
                'M:={"k":{"a":0}} <Merge> {"k":{"cb":{y:[y,y]}}}; <<<M> "k"> "cb"> 4',
                'x:= -' + '9'*200 + '; x*x',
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
    bad = propose('<<Filter> {x:<x> "ok"}> [{"ok":false},{"ok":true}]', 1)
    items, = [v for (t, _), v in bad["evidence"]["kids"] if t["k"] == "arr" and t["w"] == 1]
    items.remove(max(items, key=lambda t: t["site"]))
    invalid.append(bad)
    # The native syntax must independently justify a fresh arithmetic
    # scalar. Neither an addition nor a division can stand in for a product.
    double = "<<Fold> {[a,x]:a+a}> [2,[0,0]]"
    for src, operator in [(double, "+"), ("M:=2/3; " + double, "/")]:
        bad = propose(src, 2)
        bad["text"] = src.replace(operator, "*")
        invalid.append(bad)
    # Reusing the independent-factor proposal with a different binding
    # or turning its outer sum into a product must fail at the gate.
    shifted = "<<Fold> {[a,x]:a*(x+1)+1}> [2,[3,4]]"
    for mutation in ["a*(a+1)+1", "a*(x+1)*1"]:
        bad = propose(shifted, 1)
        bad["text"] = shifted.replace("a*(x+1)+1", mutation)
        invalid.append(bad)
    bad = propose(double, 2)
    for (fn, _), results in bad["evidence"]["answers"]:
        if fn["k"] == "test":
            for v in results:
                v["w"] = 0
    invalid.append(bad)
    bad = propose(folded, 1)
    for (t, i), values in bad["evidence"]["kids"]:
        if t["k"] == "arr" and t["h"] == [-1] and i == 0:
            values[:] = [v for v in values if not v["h"]]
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

    rejected = [[0, "<<Filter> Not> [true]"], [1, "<<Filter> {x:x == x}> [1]"],
                [6, "<Flatten> [[1],[2]]"], [6, "A := <Flatten> []; 0"],
                [6, (repo / "examples/pairs.nfj").read_text()],
                [1, moved + "{x:y:=[x,x]; [y,y]}]]; {<$f> 7}"],
                [1, (repo / "examples/fibonacci.nfj").read_text()],
                [6, (repo / "examples/baskets.nfj").read_text()],
                [0, folded], [6, "<Fold> {z:z}"], [6, "<Fold> Not"],
                [6, "<<Fold> {[a,x]:a*a}> [2,[0,0]]"], [6, "<<Fold> {[a,x]:[a,{y:a}]}> [0,[1,2]]"],
                [6, "<<Fold> {[[a,b],x]:[a,a]}> [[0,0],[1,2]]"],
                [3, "DUP:={y:[y,y]}; <<Fold> {[a,x]:<DUP> a}> [0,[1,2]]"],
                [3, "<<Fold> {[a,x]:y:=a; y*y}> [2,[1,2]]"],
                [6, "F:=Fold; <<F> {[a,x]:[a,a]}> [0,[1,2]]"],
                [6, "S:={v:v*v}; <<Fold> {[a,x]:<S> a}> [2,[0,0]]"],
                [6, "<<Fold> {[a,x]:a*a+1}> [2,[0,0]]"],
                [6, "<<Fold> {[a,x]:y:=(a+1)*2; y*y}> [2,[0,0]]"],
                [6, "<<Fold> {[a,x]:(a+1)*(-a)}> [2,[0,0]]"],
                [6, "<<Fold> {[a,x]:y:=a+1; y*y}> [2,[1,2]]"],
                [6, "S:={v:v*v}; <<Fold> {[a,x]:<S> (a+1)}> [2,[0,0]]"],
                [6, "<<Fold> {[a,x]:a*(a+1)+1}> [2,[3,4]]"],
                [6, "<<Fold> {[a,x]:x:=a+1; a*x+1}> [2,[3,4]]"],
                [6, "<<Fold> {[a,x]:[b,k]:=[a,a+1]; b*k+1}> [2,[3,4]]"],
                [6, "<<Fold> {[a,x]:a*x+1}> [2,[1,2,3,<<Fold> {[y,z]:y+y}> [1,[2,3]]]]"],
                [6, "(s:=2;for x in [0,0] (s=s*s);s)"],
                [2, four], [0, "<<Map> {x:x}> [1,2]"], [0, "x:=1; [x,x]"],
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
    sub = [[3, four], [1, "<<Map> {x:x}> [0,1]"], [1, "<<Filter> Not> [true,false]"], [1, folded], *rejected]
    if run_batch(sub, build, lean_generator=True, interpreted=True) != run_batch(
            sub, build, lean_generator=True):
        raise AssertionError("fallback generation")
    print(f"Compiled and interpreted drivers agree on {replay_count + len(sub)} targeted cases.")
    def stream(flag, lines):
        data = "".join(json.dumps(item, ensure_ascii=False) + "\n" for item in lines)
        out = subprocess.check_output([str(build / "nfj-depth"), flag], input=data.encode("utf-8"))
        return [json.loads(line) for line in out.splitlines()]

    check_filters(build, stream)
    check_folds(build, stream)
    if stream("--stream", pairs + rejected) != result:
        raise AssertionError("streaming execution")
    # A certified expression can fail when evaluated. Never evaluate in check-only mode.
    items = [[3, four], [2, four], [0, "1/0"], [0, "1+"], [1, "a:=3; [a,a]"]]
    if stream("--check-stream", items) != [{"certified": b} for b in [True,False,True,False,True]]:
        raise AssertionError("streaming certification")
    # The exhaustive comparison is a test oracle only. Each --infer-stream
    # response uses one bounded generation and validation.
    programs = sources + ["[", "badname", 'DUP := {$x: [$x, $x]}; ' + '<DUP> '*7 + '0']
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
