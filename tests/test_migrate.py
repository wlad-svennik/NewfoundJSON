"""The pre-branch syntax is accepted by the converter only."""
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import NewfoundJSON as nj
from tools.migrate import migrate


class MigrationTests(unittest.TestCase):
    def test_operators_and_trivia(self):
        src = ('A = ["a:=b", "=="]; -- := and =\n'
               '(x=0; for i in [2,3] (x:=x+i); [A,x,x==5,x!=5])')
        new = migrate(src)
        self.assertEqual(new, ('A := ["a:=b", "=="]; -- := and =\n'
                               '(x:=0; for i in [2,3] (x=x+i); [A,x,x==5,x!=5])'))
        self.assertEqual(nj.fmt(nj.run(new)), '[["a:=b", "=="], 5, true, false]')

    def test_scopes(self):
        for old, answer in [
            ("let x = 2; x = x + 3 in x", "5"),
            ("let [a,b] = [2,3] in a*b", "6"),
            ("let x = let t = 3 in t + 1 in x", "4"),
            ("2 * let x = 3 in x+4", "14"),
            ("let $f = {x:x+1} in {<$f> 41}", "42"),
            ("(let=3; in=2; let-in)", "1"),
            ("A = 10\n- 2; A", "8"),
            ("A = 1\n<LT> 2; A", "true"),
            ("(x=4; x:=x\n- 2; x)", "2"),
        ]:
            with self.subTest(old=old):
                self.assertEqual(nj.fmt(nj.run(migrate(old))), answer)

    def test_does_not_run_code_or_guess_syntax(self):
        self.assertEqual(migrate("A=1/0; A"), "A:=1/0; A")
        with self.assertRaises(nj.SyntaxErr):
            migrate("A:=42; A")

    @unittest.skipUnless((ROOT / "native/nfj").exists(), "build native/nfj first")
    def test_layout_keeps_tabs(self):
        old = 'F =\n\tλx (y = x; y := y+1; y)\nF\n\t41'
        new = migrate(old, tabs=True)
        self.assertEqual(new, 'F :=\n\tλx (y := x; y = y+1; y)\nF\n\t41')
        self.assertEqual(subprocess.check_output([ROOT / "native/nfj", "--tabs"],
                                                 text=True, input=new).strip(), "42")


if __name__ == "__main__":
    unittest.main()
