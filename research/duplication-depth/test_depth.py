"""Regression tests for depth.py. These test the checker, not the theorem."""
import json
from pathlib import Path
import subprocess
import sys
import unittest
from unittest.mock import patch

from depth import REPO, check, DepthError, nf

ROOT = Path(__file__).resolve().parent
T = 'TWICE := {$f: {$x: <$f> <$f> $x}}; INC := {x:x+1}; '


class CheckerTests(unittest.TestCase):
    def test_default_depth_cli(self):
        def cli(tool, *args, src):
            return subprocess.run([sys.executable, ROOT / tool, *args], input=src,
                                  text=True, capture_output=True)

        six = 'DUP := {$x: [$x, $x]}; ' + '<DUP> '*6 + '0'
        seven = six[:-1] + '<DUP> 0'
        self.assertEqual(cli('depth.py', src=six).stdout.strip(), 'CERTIFIED at depth 6')
        self.assertEqual(cli('depth.py', src=seven).returncode, 1)
        self.assertEqual(cli('depth.py', '-d', '7', src=seven).returncode, 0)
        self.assertEqual(cli('depth.py', '-d', '0', src=six).returncode, 1)
        proposal = json.loads(cli('export.py', src='1').stdout)
        self.assertEqual((proposal['depth'], proposal['evidence']['d']), (6, 6))
        self.assertEqual(json.loads(cli('export.py', '-d', '0', src='1').stdout)['depth'], 0)

    def peak(self, src, d):
        self.assertEqual(check(src, d), d, src)
        if d:
            with self.assertRaises(DepthError, msg=src):
                check(src, d-1)

    def test_static_only(self):
        with patch.object(nf, 'eval_expr', side_effect=AssertionError):
            self.peak(T + '<<<TWICE> TWICE> INC> 0', 3)
            self.peak('<<Map> {y:1/0}> [1,2]', 1)
            self.peak('<3> 4', 0)

    def test_filter(self):
        self.peak("Filter", 0)
        self.peak("<Filter> Not", 0)
        self.peak("Filter:={x:x+1}; <Filter> 1", 0)
        self.peak("<<Filter> {x:[x,x]}> []", 0)
        self.peak("F:=Filter; <<F> Not> [false]", 1)
        self.peak("<<Filter> {x:x <GT> 0}> [3,0,3,-2,4]", 1)
        self.peak('<<Filter> {"a":true,"b":false}> ["a","b"]', 1)
        self.peak((REPO / "examples/paid.nfj").read_text(), 1)
        with patch.object(nf, "eval_expr", side_effect=AssertionError):
            self.peak("<<Filter> {x:1/0}> [1,2]", 1)

    def test_filter_copies(self):
        self.peak("<<Filter> Not> [<3> 2]", 1)
        self.peak("a:=[<3> 2]; [a,<<Filter> Not> a]", 2)
        self.peak("<<Filter> {x:x == x}> [1]", 2)
        self.peak("k:=3; k=k*k; <<Filter> {x:x <GT> k}> [2,12]", 2)
        self.peak("<<Filter> Not> <<Filter> Not> [false,true]", 2)
        self.peak("<<Map> <Filter> Not> [[true,false],[false]]", 2)
        self.peak("F:=<Filter> Not; [<F> [false,true],<F> [false]]", 2)
        self.peak("[x]:=<<Filter> Not> [true,false]; [x,x]", 2)

    def test_filter_moved_callback(self):
        prefix = "[[$flag,$f]]:=<<Filter> {[$yes,$g]:$yes}> [[false,{x:x}],[true,"
        src = prefix + "{x:y:=[x,x]; [y,y]}]]; {<$f> 7}"
        self.peak(src, 2)
        self.assertEqual(nf.fmt(nf.run(src)), "[[7, 7], [7, 7]]")
        self.peak(prefix + "<Filter> Not]]; {<$f> [false,true]}", 2)

    def test_self_application(self):
        self.peak(T + '<TWICE> TWICE', 2)
        self.peak(T + '<<<TWICE> TWICE> INC> 0', 3)
        self.peak(T + '<<TWICE> <TWICE> INC> 0', 2)
        self.peak('ID:={$x:$x}; <ID> ID', 1)

    def test_iteration(self):
        for i in range(1, 9):
            src = T + '<' + '<TWICE> '*i + 'INC> 0'
            self.peak(src, i)
            self.assertEqual(nf.fmt(nf.run(src)), str(2**i))

    def test_affine_fold(self):
        self.peak("Fold", 0)
        self.peak("Fold:={x:x+1}; <Fold> 1", 0)
        self.peak("<Fold> {[a,x]:x}", 0)
        self.peak("<<Fold> {[a,x]:a+x}> [0,[1]]", 0)
        self.peak("<<Fold> {[a,x]:1/0}> [1,[]]", 0)
        with patch.object(nf, 'eval_expr', side_effect=AssertionError):
            self.peak("F:=Fold; <<F> {[a,x]:a+x}> [0,[1,2,3]]", 1)
        self.peak("<<Fold> {[a,x]:[a,x]}> [0,[1,2,3]]", 1)
        self.peak("<<Fold> {[a,x]:x+x}> [0,[2,3]]", 1)
        self.peak("<<Fold> {[a,x]:a:=x; a+a}> [1,[2,3]]", 1)
        self.peak("<<Fold> {[[a,b],x]:[a+x,b+1]}> [[0,0],[2,3]]", 1)
        self.peak("<<<Fold> {[$a,$x]:$x}> [{z:z},[{v:v*2},{v:v+3}]]> 10", 1)
        self.peak("k:=3; k=k*k; <<Fold> {[a,x]:a+k*x}> [0,[1,2]]", 2)
        self.peak("SUM:=<Fold> {[s,x]:s+x}; [<SUM> [1,[2,3]],<SUM> [0,[1]]]", 2)
        self.peak("(n:=0;s:=0;for x in [1,2] ([n,s]=[n+1,s+x]);[n,s])", 1)
        self.peak("(s:=0;for row in [[1,2],[3,4]] (for x in row (s=s+x));s)", 2)

    def test_additive_recurrences(self):
        fib = (REPO / "examples/fibonacci.nfj").read_text()
        with patch.object(nf, 'eval_expr', side_effect=AssertionError):
            self.peak(fib, 2)
        self.assertEqual(nf.fmt(nf.run(fib)), "21")
        self.peak("<<Fold> {[[a,b],x]:[b,a-b]}> [[0,1],[0,0]]", 2)
        self.peak("<<Fold> {[a,x]:y:=a; y+y}> [1,[0,0]]", 2)
        self.peak("<<Fold> {[a,x]:a+a}> [1,[" + ",".join(["0"]*128) + "]]", 2)
        self.peak("<Fold> {[a,x]:a*a}", 0)
        self.peak("<<Fold> {[a,x]:a*a}> [2,[]]", 0)

    def test_mixed_arithmetic(self):
        self.peak("(6/2)*(8/4)", 0)
        self.peak("M:=2*3; <<Fold> {[a,x]:a+a}> [2,[0,0]]", 2)
        self.peak("<<Fold> {[[a,b],x]:[b,a+b*2]}> [[0,1],[0,0]]", 2)
        self.peak("<<Fold> {[a,x]:a*x+1}> [2,[3,4]]", 1)
        self.peak("(s:=1;for x in [2,3,4] (s=s*x+1);s)", 1)
        for src in ["<<Fold> {[a,x]:a*a+1}> [2,[0,0]]",
                    "<<Fold> {[a,x]:y:=a+1; y*y}> [2,[1,2]]",
                    "<<Fold> {[a,x]:(a+1)*(a+1)}> [2,[1,2]]",
                    "S:={v:v*v}; <<Fold> {[a,x]:<S> (a+1)}> [2,[1,2]]",
                    "<<Fold> {[a,x]:a*(a+1)+1}> [2,[3,4]]",
                    "<<Fold> {[a,x]:x:=a+1; a*x+1}> [2,[3,4]]",
                    "<<Fold> {[a,x]:a*x+1}> [2,[1,2,3,<<Fold> {[y,z]:y+y}> [1,[2,3]]]]"]:
            with self.assertRaisesRegex(DepthError, "additive dependencies", msg=src):
                check(src, 6)

    def test_independent_factors(self):
        with patch.object(nf, "eval_expr", side_effect=AssertionError):
            for body in ["a*(x+1)+1", "(x+1)*a+1", "a*((x+1)*(x-1))+1",
                         "a*(x*x+1)+1", "k:=x+1; a*k+1",
                         "[y,k]:=[a,x+1]; y*k+1", "(a+1)*(x+1)+1"]:
                self.peak("<<Fold> {[a,x]:" + body + "}> [2,[3,4]]", 1)
            self.peak("<<Fold> {[a,x]:a*x+1}> [2,[1,2,3,4+5]]", 1)
            self.peak("<<Fold> {[a,x]:a*(x+1)+a}> [2,[3,4]]", 2)
            self.peak("<<Fold> {[a,x]:a:=x+1; a*a}> [2,[3,4]]", 2)
            self.peak("F:={x:x+1};<<Fold> {[a,x]:a*(<F> x)+1}> [2,[3,4]]", 1)
            self.peak("S:={[a,x]:a*(x+1)+1};<<Fold> S> [2,[3,4]]", 1)
            self.peak("(a:=2;for x in [3,4] (a=a*(x+1)+1);a)", 1)

    def test_fold_feedback(self):
        for src in ["F:=Fold; <<F> {[a,x]:[a,a]}> [0,[1,2]]",
                    "<<Fold> {[a,x]:[a,{y:a}]}> [0,[1,2]]",
                    "<<Fold> {[[a,b],x]:[a,a]}> [[0,0],[1,2]]",
                    "<<Fold> {[a,x]:<If> [x,a,a]}> [0,[true]]",
                    "<<Fold> {[a,x]:a*a}> [2,[0,0]]",
                    "S:={v:v*v}; <<Fold> {[a,x]:<S> a}> [2,[0,0]]",
                    "(s:=2;for x in [0,0] (s=s*s);s)"]:
            with self.assertRaisesRegex(DepthError, "copy", msg=src):
                check(src, 6)
        for src in ["<Fold> {z:z}", "<Fold> Not"]:
            with self.assertRaisesRegex(DepthError, "lambda", msg=src):
                check(src, 6)
        # One syntactic occurrence does not discharge copies made downstream.
        for src in ["DUP:={y:[y,y]}; <<Fold> {[a,x]:<DUP> a}> [0,[1,2]]",
                    "<<Fold> {[a,x]:y:=a; y*y}> [2,[1,2]]"]:
            with self.assertRaisesRegex(DepthError, "copy", msg=src):
                check(src, 4)

    def test_first_class_map(self):
        self.peak(T + '<TWICE> Map', 1)
        self.peak(T + '<<<TWICE> Map> INC> [[1,2],[3,4]]', 2)
        self.peak('M:=Map; A:=<M> {x:x}; <A> [0,1]', 1)
        self.peak('F:=<Map> {y:y}; [<F> [0,1], <F> [2,3]]', 2)
        self.peak('<<Map> <Map> {x:x}> [[1,2],[3,4]]', 2)

    def test_map_width(self):
        self.peak('<<Map> {x: [x,x]}> []', 0)
        self.peak('<<Map> {x:x}> [0]', 0)
        self.peak('<<Map> {x:x}> [' + ','.join(['0']*1000) + ']', 1)

    def test_map_copies_captures(self):
        for n in range(1, 7):
            self.peak('<{$x: <<Map> {y:$x}> [0,0]}> '*n + '0', n)
            self.peak('<{x: <<Map> {y:x}> [0,0]}> '*n + '0', n)
        self.peak('x:=3; x=x*x; <<Map> {y:{z:x}}> [1,2]', 2)
        self.peak('x:=3; x=x*x; <<Map> {"z":x,y:0}> ["z","z"]', 2)
        self.peak('<<Map> {x: <<Map> {y:x}> [0,0]}> [0,0]', 2)

    def test_finitary_and_high(self):
        for n in range(1, 9):
            self.peak('<{x:[x,x]}> '*n + '0', n)
            self.peak('<{$x:[$x,$x]}> '*n + '0', n)

    def test_numbers_keep_depth(self):
        self.peak('A:=2; B:=A*A; C:=B*B; D:=C*C; D', 3)
        for n in range(1, 12):
            self.peak('x:=2' + '; x=x*x'*n + '; x', n)
            self.peak('F:={x:x*x};' + '<F> '*n + '2', n)
        self.peak('x:=2; y:= -(x*x); z:=y*y; z', 2)

    def test_long_chains_rejected_without_running(self):
        self.assertRaises(DepthError, check, T + '<' + '<TWICE> '*50 + 'INC> 0', 3)
        self.assertRaises(DepthError, check, 'x:=2' + '; x=x*x'*80 + '; x', 3)
        self.assertRaises(DepthError, check, '<{x:[x,x]}> '*35+'0', 4)

    def test_disjoint_patterns_and_shadowing(self):
        self.peak('x:=3; x=x+1; x', 0)
        self.peak('[x,[y,z]]:=[1,[2,3]]; [x,y,z]', 0)
        self.peak('x:=2; ([x,y]:=[x,x]; [x,y,y])', 2)
        self.peak('x:=5; [{x: x},x]', 0)

    def test_globals_and_projections(self):
        self.peak('A:=1; B:=[A,A]; C:=[B,B]; D:=[C,C]; D', 3)
        self.peak('A:=1; B:={"x":A,"y":A}; C:=<B> "x"; [C,C]', 2)
        self.peak('A:=1; B:=[A,A]; [x,y]:=B; [y,y]', 2)
        self.peak('A:=3; F:={x:A}; [F,F]', 1)

    def test_merge_and_fallback(self):
        self.peak('M:={"k":{"a":0}} <Merge> {"k":{"cb":{y:[y,y]}}}; <<<M> "k"> "cb"> 4', 1)
        self.peak('<{"k": 1, x: [x,x]}> "foo"', 1)
        self.peak('<({} <Merge> {"k":1,x:[x,x]})> "z"', 1)

    def test_conservative_branches(self):
        self.peak('<If> [true, 1, <{x:[x,x]}> 0]', 1)
        self.peak('<{"k":0,x:[x,x]}> "k"', 1)

    def test_front_end(self):
        for bad in ['{$x: <$x> $x}', 'F:=F; F', 'a:=1; b',
                    '<{x:x}> {z:z}', '<{[x,x]:x}> [0,1]', 'F:=1; F:=2; F']:
            with self.assertRaises(nf.NewfoundJSONErr):
                check(bad, 5)

    def test_examples(self):
        for name, k in [('four',3),('grid',3),('failover',2),('overlay',2)]:
            base = ROOT if name in ('four', 'grid') else REPO
            self.peak((base/'examples'/f'{name}.nfj').read_text(), k)

    def test_global_flatten_is_outside_depth(self):
        for src in ("<Flatten> [[1]]", "A := <Flatten> []; 42"):
            with self.assertRaisesRegex(DepthError, "Flatten"):
                check(src, 6)
        with self.assertRaises(nf.StratErr):
            check("[<Flatten> []]", 6)

    def test_repository_corpus(self):
        sources = json.loads((REPO/'native'/'programs.json').read_text())
        self.assertEqual(len(sources), 73)
        self.assertEqual(max(check(s,6) for s in sources), 6)


if __name__ == '__main__':
    unittest.main()
