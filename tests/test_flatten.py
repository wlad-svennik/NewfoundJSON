# Copyright (c) 2026 R. Gutin
# SPDX-License-Identifier: BSD-3-Clause

"""Eager one-layer flattening in the prototype and native frontends."""
import json
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import NewfoundJSON as nj  # noqa: E402
import newfoundjson as nfj  # noqa: E402

NATIVE = ROOT / "native" / "nfj"
SQUARE = "<Flatten> <<Map> {x: <<Map> {y: 0}> INPUT}> INPUT"
PRODUCT = "<Flatten> <<Map> {x: <<Map> {y: [x, y]}> INPUT}> INPUT"
STAGES = ("A := <Flatten> <<Map> {x: INPUT}> INPUT; "
          "B := <Flatten> <<Map> {x: A}> A; <<Fold> {[n,x]:n+1}> [0,B]")


def doubling(items):
    return "<<Fold> {[$a,i]: <Flatten> [$a,$a]}> [[0]," + items + "]"


VALID = [
    ("<Flatten> []", []),
    ("<Flatten> [[], [], []]", []),
    ('<Flatten> [[],[1,1],[],[[2],null],[{"a":3}]]', [1, 1, [2], None, {"a": 3}]),
    ("([1,2] <Flatten> [3])", [1, 2, 3]),
    ("A := (<Flatten> [[1],[2,3]]); s:=0; for x in A (s=s+x); s", 6),
    ("<Flatten> (x:=1; [[x],[],[x+1]])", [1, 2]),
    ("A := <Flatten> [[[1]], [[2,3]]]; <Flatten> A", [1, 2, 3]),
    ("A := <Flatten> [[{x:x+1}]]; <<{[$f]: $f}> A> 3", 4),
    ('INPUT := ["b","a","b"]; ' + PRODUCT, [[x, y] for x in "bab" for y in "bab"]),
    ("INPUT := [1,2,3]; " + STAGES, 81),
    ("Flatten := <Flatten> [[1],[2]]; Flatten", [1, 2]),
    ("Flatten := {x:x+1}; <<Map> Flatten> [1,2]", [2, 3]),
    ('{"Flatten":"Flatten"} -- Flatten', {"Flatten": "Flatten"}),
]

MISPLACED = [
    "Flatten", "F := Flatten; F", "F := {x:<Flatten> x}; 0", "<Map> Flatten",
    "X := [<Flatten> []]; 0", "x := <Flatten> INPUT; x", "x := 1; <Flatten> [[x]]",
    "<Flatten> <Flatten> INPUT", "<<Flatten> []> 0", "[[1] <Flatten> [2]]",
    '<If> [true, 0, <Flatten> []]', '{"a":0, k: <Flatten> []}',
    '{"a":<Flatten> []}', "false <And> <Flatten> []", "{<Flatten> []}",
    "<<Fold> {[a,i]: <Flatten> [a,a]}> [[0],INPUT]", doubling(doubling("INPUT")),
    "(a := [0]; for i in INPUT (a = <Flatten> [a,a]); a)",
]

MALFORMED = ["null", "1", '"abc"', "{}", "[1]", "[[1],null]", "[[],{}]",
             '[{"a":1, k:k}]', "[{x:x}]", "[Map]"]


def render(src, **options):
    return json.loads(nj.fmt(nj.run(src, **options)))


class FlattenTests(unittest.TestCase):
    def test_root_calls_and_shadowing(self):
        for src, expected in VALID:
            with self.subTest(src=src):
                self.assertEqual(render(src), expected)
                self.assertEqual(render(nj.format_nfj(src)), expected)
        env = {"Flatten": nj.run("{x:x+1}")}
        self.assertEqual(render("F := Flatten; <F> 2", globals_env=env), 3)

    def test_arbitrary_json_input(self):
        for xs in ([], [True], [[1], {"a": 1}, None], [0] * 25):
            env = {"INPUT": nj.run(json.dumps(xs))}
            self.assertEqual(render(SQUARE, globals_env=env), [0] * len(xs)**2)

    def test_reject_before_evaluation(self):
        for src in MISPLACED:
            for static in (True, False):
                with self.subTest(src=src, static=static), self.assertRaisesRegex(nj.StratErr, "Flatten"):
                    nj.run("FAIL := 1/0; INPUT := [0,0,0]; " + src, check_only=static)
        nj.check_stratified(nj.lex("<Flatten> INPUT"))
        with self.assertRaisesRegex(nj.StratErr, "Flatten"):
            nj.check_stratified(nj.lex("<Flatten> [Flatten]"))

    def test_formatter_checks_placement_with_open_names(self):
        self.assertEqual(nj.format_nfj("A:=<Flatten> INPUT; A"), "A := <Flatten> INPUT;\nA\n")
        for src in MISPLACED:
            with self.subTest(src=src), self.assertRaisesRegex(nj.StratErr, "Flatten"):
                nj.format_nfj(src)

    def test_scope_stratification_and_purity(self):
        for src in ("<Flatten> MISSING", "A := <Flatten> B; B := []; A",
                    "<Flatten> [[{$x: <$x> $x}]]", "Flatten := []; Flatten := 1; 0"):
            with self.subTest(src=src), self.assertRaises(nj.StratErr):
                nj.run(src, check_only=True)
        for src in ("A := <Flatten> [[{x:x}]]; <{y:y}> A", "<Flatten> [[<{x:x}> Map]]",
                    "Flatten := {x:Map}; x := <Flatten> []; x"):
            with self.subTest(src=src), self.assertRaises(nj.PurityErr):
                nj.run(src, check_only=True)

    def test_shape_checked_eagerly(self):
        for arg in MALFORMED:
            src = f"UNUSED := <Flatten> {arg}; 0"
            with self.subTest(src=src), self.assertRaisesRegex(nj.EvalErr, "Flatten"):
                self.assertIsNone(nj.run(src, check_only=True))
                nj.run(src)
        with self.assertRaisesRegex(nj.EvalErr, "division by zero"):
            nj.run("<Flatten> [[1], [1/0]]")

    def test_budget(self):
        src = "<Flatten> [[1],[2,3],[]]"
        budget = nj.Budget()
        self.assertEqual(render(src, sandbox=True, budget=budget), [1, 2, 3])
        # Seven argument visits, one dispatch, three rows and three emitted items.
        self.assertEqual(budget.steps, 14)
        self.assertEqual(budget.alloc_nodes, 14)
        for limits, message in [({"max_steps": 13}, "step budget"),
                                ({"max_alloc_nodes": 13}, "allocation budget"),
                                ({"max_output_nodes": 3}, "output size")]:
            with self.subTest(limits=limits), self.assertRaisesRegex(nj.BudgetErr, message):
                nj.run(src, sandbox=True, budget=nj.Budget(**limits))
        with self.assertRaises(nj.SandboxErr):
            nj.run("<Flatten> [[{$x:$x}]]", sandbox=True)


@unittest.skipUnless(NATIVE.is_file(), "run native/build.sh first")
class NativeFlattenTests(unittest.TestCase):
    def test_values_and_tab_roundtrip(self):
        for src, expected in VALID:
            with self.subTest(src=src):
                self.assertEqual(nfj.evaluate(src), expected)
                tabs = nfj.paste_tabs(src)
                self.assertEqual(nfj.evaluate(nfj.from_tabs(tabs)), expected)
                self.assertEqual(render(tabs, tabs=True), expected)

    def test_host_shadow_in_tab_source(self):
        env = {"Flatten": nj.run("{x:x+1}")}
        self.assertEqual(render("F := Flatten; <F> 2", globals_env=env, tabs=True), 3)

    def test_rejection_and_runtime_errors(self):
        for src in MISPLACED:
            with self.subTest(src=src):
                full = "INPUT := [0,0,0]; " + src
                proc = subprocess.run([NATIVE, "--check-only"], input=full,
                                      text=True, capture_output=True, timeout=15)
                self.assertNotEqual(proc.returncode, 0)
                self.assertIn("Flatten", proc.stderr)
                with self.assertRaisesRegex(nfj.EvaluationError, "Flatten"):
                    nfj.evaluate("FAIL := 1/0; " + full)
        for arg in MALFORMED:
            with self.subTest(arg=arg), self.assertRaisesRegex(nfj.EvaluationError, "Flatten"):
                nfj.evaluate(f"UNUSED := <Flatten> {arg}; 0")


if __name__ == "__main__":
    unittest.main()
