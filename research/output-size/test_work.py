import random
import subprocess
import sys
import unittest
from pathlib import Path

from demo import EXAMPLES, load
from size import check, decode, evaluate, lower, run_core

INT = {"type": "integer", "x-maxEncodedBytes": 3}
ROWS = {"type": "array", "maxItems": 4, "items": INT}


class WorkTests(unittest.TestCase):
    def test_constants_and_dispatch(self):
        # One visit for the external scalar. INPUT also visits the reference
        # and its value. Addition includes the eight bytes in [123, 1].
        for expr, exact in [("1", 2), ("INPUT", 3), ("INPUT + 1", 18),
                            ("let y = INPUT in [y,y]", 17)]:
            r, _ = check(expr, INT, inputs=[123], work=True)
            self.assertEqual((r["workBound"], r["actualWork"]), (exact, [exact]))

    def test_symbolic_map(self):
        expr = "<<Map> {x:x}> INPUT"
        inputs = [list(range(n)) for n in range(5)]
        r, out = check(expr, ROWS, inputs=inputs, work_limit=58)
        self.assertEqual([decode(p) for p in out], inputs)
        self.assertEqual(r["actualWork"], [10, 22, 34, 46, 58])
        for n in (0, 1, 3, 4, 100, 10**8):
            static, _ = check(expr, dict(ROWS, maxItems=n), work=True)
            self.assertEqual(static["workBound"], 12*n+10)
            self.assertEqual(evaluate(r["workFormula"], "INPUT.maxItems", n), 12*n+10)
        low, out = check(expr, ROWS, inputs=[[]], work_limit=57)
        self.assertEqual((low["admitted"], low["actualWork"], out), (False, [], []))
        self.assertEqual(low["workSuggestions"][0]["suggested"], 3)

    def test_branch_costs_and_errors(self):
        expr = "<If> [INPUT, 1, 1/0]"
        sch = {"type":"boolean"}
        r, payloads = check(expr, sch, inputs=[True], work=True)
        self.assertEqual(payloads, [b"1"])
        self.assertEqual((r["workBound"], r["actualWork"]), (20, [7]))
        with self.assertRaisesRegex(ValueError, "division by zero .*20 work units"):
            check(expr, sch, inputs=[False], work=True)
        for src, expected in [("1/0", 15), ("UNUSED = 1 / 0; 1", 15),
                              ("<If> [1/0 == 0, 1, 1]", 22)]:
            n = check(src, INT, work=True)[0]["workBound"]
            self.assertGreaterEqual(n, expected)
            with self.assertRaisesRegex(ValueError, f"division by zero .*{expected} work units"):
                check(src, INT, inputs=[0], work_limit=n)
            # A refused plan does not evaluate even a guaranteed error.
            self.assertEqual(check(src, INT, inputs=[0], work_limit=n-1)[1], [])
        with self.assertRaisesRegex(ValueError, "division by zero .*75 work units"):
            check("<<Map> {x: 1/x}> INPUT", ROWS, inputs=[[2,0,5]], work=True)

    def test_output_only_does_not_certify_guard(self):
        expr = "<If> [{z: z}, 1, 2]"
        self.assertEqual(check(expr, INT)[0]["bound"], 1)
        with self.assertRaisesRegex(ValueError, "work uncertified"):
            check(expr, INT, work=True)
        certified, payloads = check("<If> [<And> [true, false], 1, 2]", INT, inputs=[7], work=True)
        self.assertEqual(payloads, [b"2"])
        self.assertLessEqual(certified["actualWork"][0], certified["workBound"])
        short, payloads = check("false <And> (1/0 == 0)", INT, inputs=[7], work=True)
        self.assertEqual(payloads, [b"false"])
        self.assertLess(short["actualWork"][0], short["workBound"])
        with self.assertRaises(ValueError):
            check("INPUT", INT, work=True, fuel=1)
        with self.assertRaises(ValueError):
            check("INPUT", INT, work_limit=-1)
        with self.assertRaisesRegex(ValueError, "input violates"):
            run_core("INPUT", lower(INT), values=[True], work=True)

    def test_fallback_and_missing(self):
        text = {"type":"string", "x-maxEncodedBytes":12}
        expr = '<{"a": 3, k:k}> INPUT'
        r, out = check(expr, text, inputs=["a","miss"], work=True)
        self.assertEqual(out, [b"3", b'"miss"'])
        self.assertLess(r["actualWork"][0], r["actualWork"][1])
        self.assertEqual(r["actualWork"][1], r["workBound"])
        with self.assertRaisesRegex(ValueError, "missing key.*work units"):
            check('<{"a": 3}> INPUT', text, inputs=["miss"], work=True)

    def test_repeated_higher_order_application(self):
        p = 'TWICE = {$f: {$x: <$f> <$f> $x}}; DUP = {x: [x,x]}; <<TWICE> DUP> INPUT'
        r, out = check(p, INT, inputs=[123], work=True)
        self.assertEqual(decode(out[0]), [[123,123],[123,123]])
        self.assertEqual(r["workBound"], r["actualWork"][0])

    def test_stock_comparison(self):
        name = "04-stock"
        src, schema, sample, _ = load(dict(case=name))
        alt = (EXAMPLES/name/"cached.nfj").read_text()
        for n in (0, 1, 2, 18, 120):
            schema["properties"]["stock"]["maxItems"] = n
            value = dict(sample, stock=sample["stock"][:1]*n)
            base, out = check(src, schema, inputs=[value], work=True)
            new, result = check(alt, schema, inputs=[value], work=True)
            self.assertEqual(out, result)
            for report, cost in [(base, 18*n*n+103*n+27), (new, 95*n+39)]:
                self.assertEqual(report["workBound"], cost)
                self.assertEqual(report["actualWork"], [cost])
        self.assertFalse(check(src, schema, work_limit=12000)[0]["admitted"])
        self.assertTrue(check(alt, schema, work_limit=12000)[0]["admitted"])

    def test_randomized_traces(self):
        rng = random.Random(413)
        inputs = [[rng.randrange(-99,1000) for _ in range(rng.randrange(5))]
                  for _ in range(200)]
        source = '<<Map> {x: <If> [x <LT> 0, -x, x * x]}> INPUT'
        r, outputs = check(source, ROWS, inputs=inputs, work=True)
        for x, raw, n in zip(inputs, outputs, r["actualWork"], strict=True):
            self.assertEqual(decode(raw), [-v if v<0 else v*v for v in x])
            self.assertLessEqual(n, r["workBound"])
            self.assertLessEqual(len(raw), r["bound"])

    def test_cli_and_independent_quotas(self):
        d = EXAMPLES/"14-tenant-gateway"
        args = [sys.executable, str(Path(__file__).with_name("size.py")),
                d/"transform.nfj", d/"schema.json", "--input", d/"input.json", "--json"]
        for work, size, status in [(550,59,0), (549,59,1), (550,58,1), (0,0,1)]:
            p = subprocess.run(args + ["--work-limit",str(work),"--limit",str(size)],
                               capture_output=True)
            self.assertEqual(p.returncode, status, p.stderr)
            r = decode(p.stdout)
            self.assertEqual(r["workAdmitted"], work >= 550)
            self.assertEqual(r["bytesAdmitted"], size >= 59)
            self.assertEqual(r["actualWork"], [545] if status == 0 else [])
            self.assertEqual(len(r["outputs"]), 1 if status == 0 else 0)


if __name__ == "__main__":
    unittest.main()
