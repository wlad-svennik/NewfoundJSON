# Copyright (c) 2026 R. Gutin
# SPDX-License-Identifier: BSD-3-Clause

"""Round-trip cases for the braced formatters, including negative depths."""

from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
NATIVE = ROOT / "native" / "nfj"
sys.path.insert(0, str(ROOT))
import NewfoundJSON as nj  # noqa: E402


CASES = (
    # Two applications take the depth to -2. Three braces bring it back to 1.
    (
        '<<{x: -- first\n{y: -- second\n{"z": -- sum\nx+y}}}> 20> 22',
        '<<{\nx: -- first\n{\ny: -- second\n{\n    "z": -- sum\n'
        '    x + y\n}\n}\n}> 20> 22\n',
    ),
    # A head inside two objects moves left once. Its argument returns to depth 2.
    (
        '{"a": {"b": < -- head\n-- at 1\n{n: -- at 2\nn+1} -- end\n> 41}}',
        '{\n    "a": {\n        "b": < -- head\n    -- at 1\n    {\n'
        '        n: -- at 2\n        n + 1\n    } -- end\n        > 41\n    }\n}\n',
    ),
    (
        'x := 1.00e+2\n{"a.b":[-0.1250, x, "<.>"]}',
        'x := 1.00e+2;\n{"a.b": [-0.1250, x, "<.>"]}\n',
    ),
)


class FormatStrataTests(unittest.TestCase):
    def test_python_round_trip(self):
        for src, expected in CASES:
            with self.subTest(src=src):
                self.assertEqual(nj.format_nfj(src), expected)
                self.assertEqual(nj.format_nfj(expected), expected)
                self.assertEqual(nj.run(src), nj.run(expected))

    def test_long_expression_does_not_recurse_during_comparison(self):
        src = "+".join(["1"] * 2000)
        self.assertEqual(nj.format_nfj(src), " + ".join(["1"] * 2000) + "\n")

    def test_python_rejects_field_syntax(self):
        with self.assertRaises(nj.SyntaxErr):
            nj.format_nfj('{"k": 1}.k')

    @unittest.skipUnless(NATIVE.exists(), "run native/build.sh first")
    def test_native_round_trip(self):
        for src, expected in CASES:
            for text in (src, expected):
                with self.subTest(src=text):
                    result = subprocess.run([NATIVE, "--fmt"], input=text, text=True,
                                            capture_output=True, timeout=15)
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertEqual(result.stdout, expected)
        bad = subprocess.run([NATIVE, "--fmt"], input='{"k": 1}.k', text=True,
                             capture_output=True, timeout=15)
        self.assertEqual(bad.returncode, 1)
        self.assertEqual(bad.stdout, "")


if __name__ == "__main__":
    unittest.main()
