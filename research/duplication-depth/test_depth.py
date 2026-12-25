"""Regression tests for depth.py. These test the checker, not the theorem."""
import json
from pathlib import Path
import subprocess
import sys
import unittest
from unittest.mock import patch

from depth import REPO, check, DepthError, nf

ROOT = Path(__file__).resolve().parent
T = 'TWICE = {$f: {$x: <$f> <$f> $x}}; INC = {x:x+1}; '


class CheckerTests(unittest.TestCase):
    def test_default_depth_cli(self):
        def cli(tool, *args, src):
            return subprocess.run([sys.executable, ROOT / tool, *args], input=src,
                                  text=True, capture_output=True)

        six = 'DUP = {$x: [$x, $x]}; ' + '<DUP> '*6 + '0'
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

    def test_filter_needs_a_separate_depth_rule(self):
        for src in ("Filter", "F=Filter; <<F> Not> [false]"):
            with self.assertRaisesRegex(DepthError, "Filter"):
                check(src, 6)

    def test_self_application(self):
        self.peak(T + '<TWICE> TWICE', 2)
        self.peak(T + '<<<TWICE> TWICE> INC> 0', 3)
        self.peak(T + '<<TWICE> <TWICE> INC> 0', 2)
        self.peak('ID={$x:$x}; <ID> ID', 1)

    def test_iteration(self):
        for i in range(1, 9):
            src = T + '<' + '<TWICE> '*i + 'INC> 0'
            self.peak(src, i)
            self.assertEqual(nf.fmt(nf.run(src)), str(2**i))

    def test_reject_fold(self):
        for src in ["Fold", "F=Fold; <<F> {[a,x]:[a,a]}> [0,[1,2]]"]:
            with self.assertRaisesRegex(DepthError, "polynomial fragment"):
                check(src, 6)

    def test_first_class_map(self):
        self.peak(T + '<TWICE> Map', 1)
        self.peak(T + '<<<TWICE> Map> INC> [[1,2],[3,4]]', 2)
        self.peak('M=Map; A=<M> {x:x}; <A> [0,1]', 1)
        self.peak('F=<Map> {y:y}; [<F> [0,1], <F> [2,3]]', 2)
        self.peak('<<Map> <Map> {x:x}> [[1,2],[3,4]]', 2)

    def test_map_width(self):
        self.peak('<<Map> {x: [x,x]}> []', 0)
        self.peak('<<Map> {x:x}> [0]', 0)
        self.peak('<<Map> {x:x}> [' + ','.join(['0']*1000) + ']', 1)

    def test_map_copies_captures(self):
        for n in range(1, 7):
            self.peak('<{$x: <<Map> {y:$x}> [0,0]}> '*n + '0', n)
            self.peak('<{x: <<Map> {y:x}> [0,0]}> '*n + '0', n)
        self.peak('let x=3; x=x*x in <<Map> {y:{z:x}}> [1,2]', 2)
        self.peak('let x=3; x=x*x in <<Map> {"z":x,y:0}> ["z","z"]', 2)
        self.peak('<<Map> {x: <<Map> {y:x}> [0,0]}> [0,0]', 2)

    def test_finitary_and_high(self):
        for n in range(1, 9):
            self.peak('<{x:[x,x]}> '*n + '0', n)
            self.peak('<{$x:[$x,$x]}> '*n + '0', n)

    def test_numbers_keep_depth(self):
        self.peak('A=2; B=A*A; C=B*B; D=C*C; D', 3)
        for n in range(1, 12):
            self.peak('let x=2' + '; x=x*x'*n + ' in x', n)
            self.peak('F={x:x*x};' + '<F> '*n + '2', n)
        self.peak('let x=2; y= -(x*x); z=y*y in z', 2)

    def test_long_chains_rejected_without_running(self):
        self.assertRaises(DepthError, check, T + '<' + '<TWICE> '*50 + 'INC> 0', 3)
        self.assertRaises(DepthError, check, 'let x=2' + '; x=x*x'*80 + ' in x', 3)
        self.assertRaises(DepthError, check, '<{x:[x,x]}> '*35+'0', 4)

    def test_disjoint_patterns_and_shadowing(self):
        self.peak('let x=3; x=x+1 in x', 0)
        self.peak('let [x,[y,z]]=[1,[2,3]] in [x,y,z]', 0)
        self.peak('let x=2; [x,y]=[x,x] in [x,y,y]', 2)
        self.peak('let x=5 in [{x: x},x]', 0)

    def test_globals_and_projections(self):
        self.peak('A=1; B=[A,A]; C=[B,B]; D=[C,C]; D', 3)
        self.peak('A=1; B={"x":A,"y":A}; C=<B> "x"; [C,C]', 2)
        self.peak('A=1; B=[A,A]; let [x,y]=B in [y,y]', 2)
        self.peak('A=3; F={x:A}; [F,F]', 1)

    def test_merge_and_fallback(self):
        self.peak('M={"k":{"a":0}} <Merge> {"k":{"cb":{y:[y,y]}}}; <<<M> "k"> "cb"> 4', 1)
        self.peak('<{"k": 1, x: [x,x]}> "foo"', 1)
        self.peak('<({} <Merge> {"k":1,x:[x,x]})> "z"', 1)

    def test_conservative_branches(self):
        self.peak('<If> [true, 1, <{x:[x,x]}> 0]', 1)
        self.peak('<{"k":0,x:[x,x]}> "k"', 1)

    def test_front_end(self):
        for bad in ['{$x: <$x> $x}', 'F=F; F', 'let a=1 in b',
                    '<{x:x}> {z:z}', '<{[x,x]:x}> [0,1]', 'F=1; F=2; F']:
            with self.assertRaises(nf.NewfoundJSONErr):
                check(bad, 5)

    def test_examples(self):
        for name, k in [('four',3),('grid',3),('failover',2),('overlay',2)]:
            base = ROOT if name in ('four', 'grid') else REPO
            self.peak((base/'examples'/f'{name}.nfj').read_text(), k)

    def test_repository_corpus(self):
        sources = json.loads((REPO/'native'/'programs.json').read_text())
        self.assertEqual(len(sources), 73)
        self.assertEqual(max(check(s,6) for s in sources), 6)


if __name__ == '__main__':
    unittest.main()
