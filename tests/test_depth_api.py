"""Public API tests. Also run this file outside the checkout against a wheel."""
from pathlib import Path
import shutil
import subprocess
import unittest
from unittest.mock import patch

import newfoundjson as nfj
from newfoundjson import _depth


LOOP = "(a:=2; for x in [3,4] (a=a*(x+1)+1); a)"
SQUARE = LOOP.replace("a*(x+1)+1", "a*a")
INSTALLED = (Path(nfj.__file__).parent / "bin").is_dir()


@unittest.skipUnless(INSTALLED or _depth.BINARY.is_file(), "build nfj-depth first")
class DepthApiTests(unittest.TestCase):
    def test_minimum_and_execution(self):
        self.assertEqual(nfj.infer_depth(LOOP), 1)
        self.assertEqual(nfj.evaluate(LOOP, max_depth=1), 46)
        self.assertEqual(nfj.infer_depth("42", max_depth=0), 0)
        self.assertEqual(nfj.evaluate("42", max_depth=0), 42)
        with self.assertRaises(nfj.Uncertified):
            nfj.infer_depth(LOOP, max_depth=0)
        with self.assertRaises(nfj.Uncertified):
            nfj.evaluate(LOOP, max_depth=0)

    def test_opt_in_and_no_fallback(self):
        self.assertEqual(nfj.evaluate(SQUARE), 16)
        with self.assertRaises(nfj.Uncertified):
            nfj.infer_depth(SQUARE, max_depth=12)
        with self.assertRaises(nfj.Uncertified):
            nfj.evaluate(SQUARE, max_depth=12)
        with patch.object(_depth, "BINARY", Path("/missing/nfj-depth")):
            with self.assertRaises(FileNotFoundError):
                nfj.evaluate(LOOP, max_depth=1)

    def test_new_primitives_require_the_ordinary_evaluator(self):
        for source, value in [('<Keys> {"name": 1}', ["name"]),
                              ('<Join> ["-", ["a","b"]]', "a-b"),
                              ('<Flatten> [[1], [], [2]]', [1, 2]),
                              ('A := <Flatten> [[1]]; 0', 0)]:
            with self.subTest(source=source):
                self.assertEqual(nfj.evaluate(source), value)
                with self.assertRaises(nfj.Uncertified):
                    nfj.infer_depth(source)
                with self.assertRaises(nfj.Uncertified):
                    nfj.evaluate(source, max_depth=1)
        for name in ["Keys", "Join", "Flatten"]:
            src = f"{name} := {{x:x}}; <{name}> 1"
            self.assertEqual(nfj.evaluate(src, max_depth=1), 1)

    def test_inference_does_not_execute(self):
        self.assertEqual(nfj.infer_depth("1/0"), 0)
        for source in ["1/0", "{x:x}"]:
            with self.assertRaises(nfj.EvaluationError):
                nfj.evaluate(source, max_depth=1)
        for operation in [nfj.infer_depth, nfj.evaluate]:
            with self.assertRaises(nfj.Uncertified):
                operation("[", max_depth=2)
            for cap in [True, False, -1, 1.5, "1"]:
                with self.assertRaises(ValueError):
                    operation("1", max_depth=cap)

    def test_default_limit_and_larger_override(self):
        source = "DUP:={$x:[$x,$x]}; " + "<DUP> " * 7 + "0"
        with self.assertRaises(nfj.Uncertified):
            nfj.infer_depth(source)
        self.assertEqual(nfj.infer_depth(source, max_depth=7), 7)

    def test_source_transport(self):
        source = "-- " + "a"*150000 + '\n{"text":"雪🌱", "delimiters":"\\n\\t"}'
        self.assertEqual(nfj.infer_depth(source), 0)
        self.assertEqual(nfj.evaluate(source, max_depth=0),
                         {"text": "雪🌱", "delimiters": "\n\t"})

    @unittest.skipUnless(INSTALLED, "entry points require an installed wheel")
    def test_cli(self):
        cli = shutil.which("nfj-depth")
        self.assertIsNotNone(cli)
        for args, expected in [(["--infer"], "1"), (["-d", "1"], "46")]:
            out = subprocess.check_output([cli, *args, "-e", LOOP], text=True)
            self.assertEqual(out.strip(), expected)
        for source, cap in [(LOOP, "0"), (SQUARE, "12")]:
            run = subprocess.run([cli, "-d", cap, "-e", source], capture_output=True)
            self.assertEqual(run.returncode, 1)
            self.assertFalse(run.stdout)


if __name__ == "__main__":
    unittest.main()
