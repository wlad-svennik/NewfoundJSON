import unittest

from demo import block_witness, check, inline_witness, tower, witness
from span import Interval, ROOT, measure, nf, span


class SpanTests(unittest.TestCase):
    def test_global_shifts(self):
        s = "A:={$f: {$x: <$f> <$f> $x}}; B:=<A> A; C:=<B> A; C"
        self.assertEqual(measure(s), {
            "A": Interval(-2, 0), "B": Interval(-2, 1),
            "C": Interval(-2, 2), "<result>": Interval(-2, 2),
        })

    def test_unreachable_but_evaluated(self):
        s = "A:={$x:{$y:$y}}; B:=<<A> 1> 2; 0"
        self.assertEqual(measure(s)["<result>"], Interval())
        self.assertEqual(span(s), 2)

    def test_core_conventions(self):
        for source, expected in [
            ("INPUT", 0), ("[[INPUT]]", 0), ("INPUT+1", 1), ("-INPUT", 1),
            ("{}", 1), ('{"empty":{}}', 2), ('{"a":0,k:{"x":k}}', 2),
            ("x:=INPUT; x", 1), ("<<Map> {x:x}> INPUT", 2),
            ("INPUT:=5; <{x:x}> INPUT", 1), ("Fold:={x:x}; <Fold> INPUT", 1),
            ('k:=1; {"a":{"b": k}}', 3),
        ]:
            with self.subTest(source=source):
                self.assertEqual(span(source), expected)

    def test_filter_and_promotion(self):
        self.assertEqual(measure("{INPUT}")["<result>"], Interval(-1, 1))
        self.assertEqual(span("{{INPUT}}"), 3)
        self.assertEqual(span("{$f:{<$f> 1}}"), 2)
        self.assertEqual(span("<<Filter> {x:x <GT> 1}> INPUT"), 2)
        self.assertEqual(span("<<Filter> {x:true}> <<Filter> {x:false}> INPUT"), 2)

    def test_keys_and_join(self):
        self.assertEqual(span('<Join> [",", <Keys> INPUT]'), 1)
        self.assertEqual(span('<Join> ["-", <Keys> <Merge> [INPUT, {"b":0}]]'), 2)
        source = '<Join> [<Join> ["", INPUT], INPUT]'
        self.assertEqual(span(source), 1)
        for n in [0, 1, 2, 9]:
            items = ",".join(['"x"'] * n)
            value = nf.run(f"INPUT:=[{items}]; {source}")
            self.assertEqual(nf.fmt(value), '"' + "x" * (n * n) + '"')

    def test_flatten_at_eager_roots(self):
        self.assertEqual(measure("<Flatten> INPUT")["<result>"], Interval(0, 1))
        self.assertEqual(span("INPUT <Flatten> INPUT"), 1)
        self.assertEqual(span("A := <Flatten> INPUT; B := <Flatten> A; B"), 1)
        self.assertEqual(measure("A := <Flatten> [[{x:{y:x}}]]; 0"),
                         {"A": Interval(-2, 1), "<result>": Interval()})
        self.assertEqual(span("<Flatten> <<Map> {x: <<Map> {y: [x,y]}> INPUT}> INPUT"), 2)
        pairs = (ROOT / "examples/pairs.nfj").read_text(encoding="utf-8")
        self.assertEqual(span(pairs), 2)
        expected = tuple(nf.Array((nf.Lit(x), nf.Lit(y))) for x in "ABC" for y in "ABC" if x != y)
        self.assertEqual(nf.run(pairs), nf.Array(expected))
        for bad in ("<Flatten> <Flatten> INPUT", "F := Flatten; F",
                    "<<Fold> {[a,i]: <Flatten> [a,a]}> [[0],INPUT]"):
            with self.subTest(source=bad), self.assertRaises(nf.StratErr):
                span(bad)

    def test_flatten_repeated_squaring_of_arity(self):
        # Each additional eager operation squares the previous length.
        src = "A0 := <<Map> {x: 0}> INPUT; "
        for r in range(4):
            program = src + f"A{r}"
            self.assertEqual(span(program), 2)
            output = nf.run('INPUT := [null, "a"]; ' + program)
            self.assertEqual(output, nf.Array((nf.Lit(0),) * (2 ** (2 ** r))))
            src += f"A{r+1} := <Flatten> <<Map> {{x: A{r}}}> A{r}; "

    def test_static_only(self):
        self.assertEqual(span("1 / 0"), 1)
        for bad in ("{$x: <$x> $x}", "A:=B; B:=0; A", "x"):
            with self.subTest(source=bad), self.assertRaises(nf.StratErr):
                span(bad)

    def test_no_expansion(self):
        s = "A0:={$x:$x};" + "".join(
            f"A{i+1}:=<A{i}> A{i};" for i in range(70))
        self.assertEqual(span(s + "A70"), 71)

    def test_subtotals(self):
        source = (ROOT / "examples/subtotals.nfj").read_text(encoding="utf-8")
        self.assertEqual(span(source), 2)

    def test_mutable_locals(self):
        self.assertEqual(span("(x:=1; x=2; x)"), 1)
        self.assertEqual(span("(s:=0;for x in INPUT (s=s+x);s)"), 2)
        self.assertEqual(span("(s:=0;for row in INPUT (for x in row (s=s+x)); s)"), 2)
        self.assertEqual(span("(a:=0;b:=1;for x in INPUT ([a,b]=[b,a+b]);a)"), 2)
        self.assertEqual(span("(t:=0; for i in INPUT (t=[t,t]); t)"), 2)
        self.assertEqual(span("<($f:={$x:[$x,$x]};for i in INPUT ($f={$x:<$f> <$f> $x});$f)> 0"), 3)

    def test_first_step(self):
        self.assertEqual(span("INPUT == []"), 1)
        for xs, expected in [("[]", "true"), ("[0]", "false")]:
            self.assertEqual(nf.fmt(nf.run(f"INPUT:={xs}; INPUT == []")), expected)

    def test_towers(self):
        for h in range(2, 31):
            self.assertEqual(span(witness(h)), h)
            self.assertEqual(span(inline_witness(h)), h)
            self.assertEqual(span(block_witness(h)), h)
        for h, n in [(2, 3), (3, 3), (4, 1), (5, 0)]:
            self.assertEqual(check(h, n), tower(h-1, n))
        with self.assertRaises(ValueError):
            check(5, 2)


if __name__ == "__main__":
    unittest.main()
