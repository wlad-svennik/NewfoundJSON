"""Exercise the checkout or an installed wheel through the public API."""
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import random
import unittest

import newfoundjson as nfj

EXAMPLES = Path(__file__).resolve().parent / "examples"
INT = {"type": "integer", "x-maxEncodedBytes": 3}
ROWS = {"type": "array", "maxItems": 8, "items": INT}
MAP = "<<Map> {x:x}> INPUT"
SUM = "<Fold> [{a: {x: a + x}}, 0, INPUT]"


def example(folder, filename="transform.nfj"):
    d = EXAMPLES / folder
    return ((d / filename).read_text(), json.loads((d / "schema.json").read_text()),
            json.loads((d / "input.json").read_text()))


class PythonApiTests(unittest.TestCase):
    def test_native(self):
        self.assertEqual(nfj.evaluate('F = {x: x+1}; [<F> 2, {"v": <F> 4}]'), [3, {"v": 5}])
        for src in ["1/0", "{x:x}"]:
            with self.assertRaises(nfj.EvaluationError):
                nfj.evaluate(src)

    def test_formulas_and_quotas(self):
        b = nfj.analyze(MAP, ROWS, max_output_bytes=40, max_work=105)
        self.assertEqual((b.output_bytes, b.work, b.bytes_admitted, b.work_admitted),
                         (40, 106, True, False))
        self.assertIn("INPUT.maxItems", b.work_formula)
        with self.assertRaises(nfj.BudgetExceeded) as cm:
            nfj.compile(MAP, ROWS, max_output_bytes=39, max_work=106)
        self.assertFalse(cm.exception.bounds.bytes_admitted)
        with nfj.compile(MAP, ROWS, max_output_bytes=40, max_work=106) as plan:
            r = plan.measure([123]*8)
            self.assertEqual((r.output_bytes, r.work), (40, 106))
            self.assertEqual(plan.run([]), [])
        plan.close()
        with self.assertRaisesRegex(RuntimeError, "closed"):
            plan.run([])

    def test_size_only_and_refusals(self):
        src = "<If> [<And> [true, false], 1, 2]"
        self.assertEqual(nfj.check_size(src, INT), 1)
        for program, schema in [(src, INT), ("UNBOUND", INT), (MAP, {"type": "array"})]:
            with self.assertRaises(nfj.Uncertified):
                nfj.compile(program, schema)
        with self.assertRaises(nfj.Uncertified):
            nfj.analyze(MAP, ROWS, max_work=-1)

    def test_session_validation_and_snapshot(self):
        schema = dict(ROWS, items=INT.copy())
        with nfj.compile(MAP, schema) as p:
            schema["items"]["type"] = "string"
            schema["maxItems"] = 0
            for bad in [[True], [1234], [float("nan")], [1]*9, 1]:
                with self.assertRaises(nfj.InputError):
                    p.run(bad)
                self.assertEqual(p.run([1]), [1])

    def test_unicode_and_concurrent_use(self):
        values = ["a\nb", "雪", "🌱", '"', "!", "\t", "\r"] * 3
        with nfj.compile("INPUT", {"type": "string", "maxLength": 5}) as plan:
            with ThreadPoolExecutor(max_workers=4) as pool:
                self.assertEqual(list(pool.map(plan.run, values)), values)
            r = plan.measure("雪")
            self.assertEqual(r.output_bytes, len(r.raw))
            self.assertEqual(r.value, "雪")

    def test_all_examples(self):
        folders = sorted(EXAMPLES.glob("[0-9][0-9]-*"))
        self.assertEqual(len(folders), 14)
        for folder in folders:
            with self.subTest(folder=folder.name):
                src, schema, data = example(folder.name)
                with nfj.compile(src, schema) as p:
                    r = p.measure(data)
                    self.assertEqual(r.value, p.run(data))
                    self.assertLessEqual(r.output_bytes, p.bounds.output_bytes)
                    self.assertLessEqual(r.work, p.bounds.work)
        for name, bound in [("transform.nfj", 271587), ("cached.nfj", 11439)]:
            src, schema, _ = example("04-stock", name)
            b = nfj.analyze(src, schema, max_work=12000)
            self.assertEqual((b.work, b.admitted), (bound, name == "cached.nfj"))


class FoldTests(unittest.TestCase):
    def test_add_empty_and_prefixes(self):
        with nfj.compile(SUM, ROWS, max_output_bytes=19, max_work=407) as p:
            self.assertEqual((p.bounds.output_bytes, p.bounds.work), (19, 407))
            self.assertEqual(p.measure([]), nfj.Receipt(b"0", 1))
            rng = random.Random(4)
            for _ in range(100):
                xs = [rng.randint(-99, 999) for _ in range(rng.randrange(9))]
                r = p.measure(xs)
                self.assertEqual(r.value, sum(xs))
                self.assertLessEqual(r.output_bytes, p.bounds.output_bytes)
                self.assertLessEqual(r.work, p.bounds.work)

    def test_left_order_and_seed(self):
        with nfj.compile("<Fold> [{a: {x: a - x}}, -1, INPUT]", ROWS) as p:
            self.assertEqual(p.run([10, 5, 2]), -18)
        src = '<Fold> [{a: {x: x}}, {"a": -2}, INPUT]'
        with nfj.compile(src, ROWS) as p:
            self.assertEqual(p.bounds.output_bytes, 9)
            self.assertEqual(p.run([]), {"a": -2})
            self.assertEqual(p.run([123, 42]), 42)
        with nfj.compile(SUM, dict(ROWS, maxItems=0)) as p:
            self.assertEqual(p.bounds.work, 1)
            self.assertEqual(p.run([]), 0)

    def test_amplification(self):
        src = "<Fold> [{a: {x: [a,a]}}, 0, INPUT]"
        with self.assertRaises(nfj.BudgetExceeded):
            nfj.compile(src, ROWS, max_output_bytes=1275)
        with nfj.compile(src, ROWS, max_output_bytes=1276) as p:
            self.assertEqual(p.measure([1]*8).output_bytes, 1276)
        with self.assertRaises(nfj.Uncertified):
            nfj.compile(src, dict(ROWS, maxItems=300))

    def test_invoice(self):
        src, schema, data = example("11-line-totals", "invoice.nfj")
        with nfj.compile(src, schema, max_work=30790) as p:
            self.assertEqual(p.measure(data), nfj.Receipt(b"6688", 360))
            self.assertEqual(p.run(data*50), 334400)

    def test_error_then_recovery(self):
        src = "<Fold> [{a: {x: a / x}}, 1, INPUT]"
        with nfj.compile(src, ROWS) as p:
            with self.assertRaisesRegex(nfj.EvaluationError, "division by zero .*40 work units"):
                p.run([0, 2])
            self.assertEqual(p.run([2]), 0.5)
        with self.assertRaises(nfj.BudgetExceeded):
            nfj.compile(src, ROWS, max_work=511)

    def test_refuse_invalid_forms_and_limits(self):
        for src in [SUM.replace("{a:", "{$a:"), SUM.replace("a + x", "INPUT"),
                    SUM.replace("a + x", "{z:z}"), SUM.replace("0, INPUT", "1/0, INPUT"),
                    SUM.replace("0, INPUT", "0, [1]")]:
            with self.subTest(src=src), self.assertRaises(nfj.Uncertified):
                nfj.compile(src, ROWS)
        for s in [INT, dict(ROWS, maxItems=4097)]:
            with self.assertRaises(nfj.Uncertified):
                nfj.compile(SUM, s)
        with nfj.compile("Fold = {x:x}; <Fold> INPUT", INT) as p:
            self.assertEqual(p.run(123), 123)


if __name__ == "__main__":
    unittest.main()
