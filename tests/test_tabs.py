"""Regression tests for the verified layout reader. Run after ./native/build.sh."""
import json
from pathlib import Path
import subprocess
import sys
import unittest

import NewfoundJSON as prototype
import newfoundjson as nfj

ROOT = Path(__file__).resolve().parents[1]
NATIVE = ROOT / "native" / "nfj"
EXAMPLES = ROOT / "examples"


def cli(*args, src="", ok=True):
    p = subprocess.run([NATIVE, *args], input=src, capture_output=True,
                       text=True, timeout=15)
    if p.returncode != (0 if ok else 1):
        raise AssertionError((args, src, p.returncode, p.stdout, p.stderr))
    return (p.stdout if ok else p.stderr).strip()


def to_tabs(src):
    # Whitespace-only rows can carry the starting column of a prefix call.
    return subprocess.run([NATIVE, "--to-tabs"], input=src, capture_output=True,
                          check=True, text=True, timeout=15).stdout


@unittest.skipUnless(NATIVE.exists(), "run native/build.sh first")
class TabTests(unittest.TestCase):
    def value(self, src, expected):
        # Read once in each frontend, and verify the exported ordinary text.
        self.assertEqual(cli("--tabs", "--check-only", src=src), "OK")
        self.assertEqual(json.loads(cli("--tabs", src=src)), expected)
        expanded = nfj.from_tabs(src)
        self.assertEqual(nfj.evaluate(expanded), expected)
        self.assertEqual(json.loads(prototype.fmt(prototype.run(src, tabs=True))), expected)

    def test_files(self):
        for stem in ["failover", "fibonacci"]:
            plain = EXAMPLES / (stem + ".nfj")
            layout = plain.with_suffix(".nfjt")
            ordinary = json.loads(cli(plain))
            self.assertEqual(json.loads(cli("--pretty", layout)), ordinary)
            self.value(layout.read_text(), ordinary)
            p = subprocess.run([sys.executable, ROOT / "NewfoundJSON.py", layout],
                               check=True, text=True, capture_output=True)
            self.assertEqual(json.loads(p.stdout), ordinary)
        self.assertEqual(cli(EXAMPLES / "fibonacci.nfjt"), "21")

    def test_association(self):
        self.value("F = {x:x+1}\nG = {x:x*2}\nF G\n\t10", 21)
        self.value("F = {x:x+1}\nG = {x:x*2}\nF\nG\n\t10", 21)
        self.value("F = {x:{y:x-y}}\nF\n\t10\n\t\t3", 7)
        self.value("λx\nx\n3 + 4", 7)
        self.value("λx\nx\nλy\ny\n8", 8)

    def test_ordinary_corpus_to_tabs(self):
        programs = json.loads((ROOT / "native" / "programs.json").read_text())
        programs.extend(p.read_text() for p in EXAMPLES.glob("*.nfj"))
        for src in programs:
            with self.subTest(src=src):
                out = to_tabs(src)
                self.assertEqual(cli("--tabs", src=out), cli(src=src))

    def test_aligned_heads_and_names(self):
        out = to_tabs("2 <{[a,b]:a+b}> 3")
        self.assertEqual(out, "\t2 \n({\n\t[a,b]:a+b\n})\n\t 3")
        self.assertEqual(cli("--tabs", src=out), "5")
        self.assertTrue(cli("--tabs", src=out.replace("\t2", "2"), ok=False))
        src = "UNUSED={$t1_x:$t1_x}; <{$x:{$x:$x}}> 42"
        out = to_tabs(src)
        self.assertNotRegex(out, "[<>]")
        self.assertIn("UNUSED", cli("--to-nfj", src=out))
        self.assertEqual(cli("--tabs", src=out), "{$x: $x}")

    def test_printed_whitespace_and_data(self):
        src = '-- ignore {"<>\\\r\n\t<{"{-->":7,x:x}>\t"{-->"\r'
        self.assertEqual(cli("--tabs", src=to_tabs(src)), "7")
        s = '"λ\\t\\"<>--{\\\\}😀"'
        self.assertEqual(to_tabs(s), s)
        self.assertEqual(json.loads(cli("--tabs", src=to_tabs(s))), json.loads(s))
        long_string = '"' + "a" * 250000 + '"'
        self.assertEqual(cli("--tabs", src=to_tabs("<{$x:$x}> " + long_string)), long_string)

    def test_printing_requires_only_scope(self):
        for src in ("1/0", "<{x:x}> {n:n}"):
            self.assertEqual(cli("--tabs", src=to_tabs(src), ok=False), cli(src=src, ok=False))
        for src in ("{$x:<$x> $x}", "BAD = MISSING; 3", "1 +"):
            self.assertTrue(cli("--to-tabs", src=src, ok=False))

    def test_computed_heads_and_shadowing(self):
        # Both high locals are spelled $x. They occupy distinct namespaces.
        self.value("APPLY =\n\tλ$x\n\t\tλ$x\n\t$x\n\t\t$x\n"
                   "APPLY\n\t{n:n+1}\n\t\t41", 42)
        self.value("TWICE =\n\tλ$f\n\t\tλ$x\n\t$f $f\n\t\t$x\n"
                   "TWICE\n\tTWICE\n\t\t{n:n+1}\n\t\t\t0", 4)
        self.value("λ$x\n$x\n\tλ$y\n\t$y\n\t9", 9)

    def test_inline_and_multiline_groups(self):
        self.value('INC = {x:x+1}\n{\n  "x": INC\n\t  4,\n\t  "ys": [1,2]\n}',
                   {"x": 5, "ys": [1, 2]})
        self.value('F = {"x": 3, k: k}\nF\n\t"y"', "y")
        self.value("AT1 =\n\tλ$f {\n\t  $f\n\t\t  1\n\t}\nAT1\n\t{n:n+1}", 2)
        self.value("let x = 2; y = 4 in x*y", 8)
        self.value('λx\n\tλy\n\tx\n1\n\t2', 1)

    def test_bulk_operations(self):
        self.value("Fold\n\t\tλ[a,x]\n\t\ta+x\n\t\t[0,[1,2,3]]", 6)
        self.value("Map\n\t{n:n*n}\n\t\t[3,4]", [9,16])
        self.value("Filter\n\t{n:n <GT> 0}\n\t\t[-1,0,3]", [3])
        self.value("(\n  n=0;\n  for xs in [[1],[2,3]] (\n"
                   "    for x in xs (\n      n:=n+x\n    )\n  );\n  n\n)", 6)
        self.value("Fold\n\t{[$f,$x]:$x}\n\t\t[{x:x},[{x:x+1}]]\n\t\t\t41", 42)

    def test_spaces_comments_and_escapes(self):
        s = (EXAMPLES / "fibonacci.nfjt").read_text()
        self.value(s.replace("  ", "       ").replace("\n", "\r\n"), 21)
        self.value('  -- λ and } are comments\rF = {x:x}\rF -- hello\tλ\r'
                   '\t   "λ\\n\\t\\\"--(\\u2603"', 'λ\n\t"--(☃')
        self.value('["\\u0000","λ","😀",1.25e+2]', ["\x00", "λ", "😀", 125])

    def test_bad_layout(self):
        for src in ["F\n \t1", "F\t1", "F\n\t\t1", "F\n    1", "λx", "λ42\n42",
                    "ID = {x:x}\nID\n    3", "λ$x\n$x\n\t$x", "λ$x\nλ$x",
                    "X=Y\nY=2\nX", "X=1\nX=2\nX", "F = {n:n}", "[1,2}",
                    "{\n  \"k\": 1\n}", "(\n  x=0;\n\t  x:=1;\n  x\n)",
                    "(\n  x=0;\n  for y in [1] (\n\t    x:=y\n  );\n  x\n)"]:
            with self.subTest(src=src):
                self.assertTrue(cli("--tabs", "--check-only", src=src, ok=False))

    def test_low_runtime_check(self):
        # Scope and static purity both succeed; the runtime data pattern must fail.
        src = "D =\n\tλx\nx\n\tx\n\nF = <<Fold> {[$a,$x]:$x}> [0,[D]]\nF\n\tD"
        self.assertEqual(cli("--tabs", "--check-only", src=src), "OK")
        self.assertIn("low", cli("--tabs", src=src, ok=False))

    def test_export_is_syntax_only(self):
        self.assertIn("INPUT", nfj.from_tabs("Map\n\t{x:x+1}\n\t\tINPUT"))
        self.assertEqual(cli("--tabs", "--check-only", "-e", "1/0"), "OK")
        with self.assertRaises(nfj.NewfoundJSONError):
            nfj.from_tabs("F\n\t\t1")
        # No heuristic detects layout in an ordinary file or stdin stream.
        self.assertTrue(cli(src="λx\nx\n3", ok=False))

    def test_preview(self):
        page = cli("--tabs-html", src="\t  <script> &\n\t\t  arg\n  end")
        self.assertIn("<span>\t</span>  &lt;script&gt; &amp;", page)
        self.assertIn("<span>\t</span><span>\t</span>  arg\n  end", page)
        self.assertNotIn("<script>", page)


if __name__ == "__main__":
    unittest.main()
