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
        self.assertEqual(nfj.evaluate('F := {x: x+1}; [<F> 2, {"v": <F> 4}]'), [3, {"v": 5}])
        for src in ["1/0", "{x:x}"]:
            with self.assertRaises(nfj.EvaluationError):
                nfj.evaluate(src)

    def test_flatten_is_outside_schema_plans(self):
        self.assertEqual(nfj.evaluate("<Flatten> [[1],[2]]"), [1, 2])
        for src in ("<Flatten> [INPUT,INPUT]", "A := <Flatten> [INPUT]; 0"):
            with self.assertRaisesRegex(nfj.Uncertified, "Flatten"):
                nfj.compile(src, ROWS)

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

    def test_key_lists_in_map_and_join(self):
        rows = {"type": "array", "maxItems": 4, "items": {"x-maxEncodedBytes": 128}}
        src = '<Join> [",", <<Map> {x: <Join> ["|", <Keys> x]}> INPUT]'
        with nfj.compile(src, rows) as plan:
            with self.assertRaises(nfj.EvaluationError):
                plan.run([3])
            for xs in ([], [{}], [{"x": 1, "z": 2}, {"y": 0}], [{"💡": 1, "λ": 0}] * 4):
                r = plan.measure(xs)
                self.assertEqual(r.value, ",".join("|".join(row) for row in xs))
                self.assertLessEqual(r.work, plan.bounds.work)
                self.assertLessEqual(r.output_bytes, plan.bounds.output_bytes)

    def test_size_only_and_refusals(self):
        src = "<If> [{z: z}, 1, 2]"
        self.assertEqual(nfj.check_size(src, INT), 1)
        for program, schema in [(src, INT), ("UNBOUND", INT), (MAP, {"type": "array"})]:
            with self.assertRaises(nfj.Uncertified):
                nfj.compile(program, schema)
        with self.assertRaises(nfj.Uncertified):
            nfj.analyze(MAP, ROWS, max_work=-1)

    def test_final_branch_bounds_whole_arrays(self):
        src = "<If> [INPUT, [1000, 0], [0, 1000]]"
        schema = {"type": "boolean"}
        self.assertEqual(nfj.check_size(src, schema), 9)
        with nfj.compile(src, schema, max_output_bytes=9) as plan:
            for flag, expected in [(True, [1000, 0]), (False, [0, 1000])]:
                r = plan.measure(flag)
                self.assertEqual((r.value, r.output_bytes), (expected, 9))
        with self.assertRaises(nfj.BudgetExceeded):
            nfj.compile(src, schema, max_output_bytes=8)
        # An intermediate branch must still expose the individual integer slots.
        with nfj.compile("[a, b] := " + src + "; a + b", schema) as plan:
            self.assertEqual([plan.run(x) for x in (True, False)], [1000, 1000])

    def test_short_circuit_logic_and_tuple_unpacking(self):
        pred = "<<Filter> {x: (x <GT> 0) <And> (x <LT> 100)}> INPUT"
        with nfj.compile(pred, ROWS) as plan:
            r = plan.measure([-5, 0, 12, 100, 42, 999])
            self.assertEqual(r.value, [12, 42])
            self.assertLessEqual(r.work, plan.bounds.work)
            self.assertLessEqual(r.output_bytes, plan.bounds.output_bytes)
        logic_out = '{"ok": (INPUT <GT> 0) <Or> (INPUT == -1), "safe": false <And> (1/0 == 0)}'
        with nfj.compile(logic_out, INT) as plan:
            for val, ok in [(-1, True), (0, False), (5, True)]:
                r = plan.measure(val)
                self.assertEqual(r.value, {"ok": ok, "safe": False})
                self.assertLessEqual(r.work, plan.bounds.work)
                self.assertLessEqual(r.output_bytes, plan.bounds.output_bytes)
        branch_block = """(
          pos := 0;
          cnt := 0;
          neg := 0;
          for x in INPUT (
            if (x <GT> 0) <And> (x <LT> 100) (pos = pos + x; cnt = cnt + 1)
            else (neg = neg + 1)
          );
          [pos, cnt, neg]
        )"""
        with nfj.compile(branch_block, ROWS) as plan:
            for xs in ([], [-3, 10, 250, 25], [50] * 8):
                r = plan.measure(xs)
                expected_pos = sum(x for x in xs if 0 < x < 100)
                expected_cnt = sum(1 for x in xs if 0 < x < 100)
                self.assertEqual(r.value, [expected_pos, expected_cnt, len(xs) - expected_cnt])
                self.assertLessEqual(r.work, plan.bounds.work)
                self.assertLessEqual(r.output_bytes, plan.bounds.output_bytes)
        for schema in (ROWS, {"x-maxEncodedBytes": 24}):
            with nfj.compile("[a, b, c] := INPUT; a + b + c", schema) as plan:
                r = plan.measure([10, 20, 30])
                self.assertEqual(r.value, 60)
                self.assertLessEqual(r.work, plan.bounds.work)
                self.assertLessEqual(r.output_bytes, plan.bounds.output_bytes)
                with self.assertRaises(nfj.EvaluationError):
                    plan.run([10, 20])
        obj_schema = {
            "type": "object",
            "additionalProperties": False,
            "required": ["port", "tls"],
            "properties": {"port": INT, "tls": {"type": "boolean"}},
        }
        surface_prog = '{"port": if <INPUT> "tls" (<INPUT> "port") else (80)}'
        with nfj.compile(surface_prog, obj_schema) as plan:
            self.assertEqual(plan.run({"port": 443, "tls": True}), {"port": 443})
            self.assertEqual(plan.run({"port": 443, "tls": False}), {"port": 80})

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


class FilterPlanTests(unittest.TestCase):
    def test_all_kept_and_all_dropped(self):
        source = "<<Filter> {x:x <GT> 0}> INPUT"
        with nfj.compile(source, ROWS, max_output_bytes=40, max_work=282) as plan:
            self.assertEqual((plan.bounds.output_bytes, plan.bounds.work), (40, 282))
            self.assertIn("INPUT.maxItems", plan.bounds.work_formula)
            for row, result in [([123]*8,[123]*8), ([-10]*8,[])]:
                receipt = plan.measure(row)
                self.assertEqual(receipt.value, result)
                self.assertEqual(receipt.work, 282)
            self.assertEqual(plan.measure([123]*8).output_bytes, 40)
            self.assertEqual(plan.run([]), [])
        for limits in (dict(max_work=281), dict(max_output_bytes=39)):
            with self.assertRaises(nfj.BudgetExceeded):
                nfj.compile(source, ROWS, **limits)

    def test_filter_callback_and_composition(self):
        for source in ["$p:={x:x <GT> 0}; {<<Filter> $p> INPUT}",
                       "<<Map> {x:x}> <<Filter> {x:x <GT> 0}> INPUT"]:
            with nfj.compile(source, ROWS) as plan:
                for xs in [[],[3,0,3,-2,4],[-42]*8,[123]*8]:
                    r = plan.measure(xs)
                    self.assertEqual(r.value, [x for x in xs if x > 0])
                    self.assertEqual(r.value, nfj.evaluate('INPUT:='+json.dumps(xs)+'; '+source))
                    self.assertLessEqual(r.work, plan.bounds.work)
                    self.assertLessEqual(r.output_bytes, plan.bounds.output_bytes)

    def test_filter_errors_are_charged(self):
        with nfj.compile("<<Filter> {x:1}> INPUT", ROWS) as plan:
            self.assertEqual(plan.run([]), [])
            with self.assertRaisesRegex(nfj.EvaluationError, "boolean .*114 work units"):
                plan.run([123]*8)
            self.assertEqual(plan.bounds.work, 114)
        with nfj.compile("<<Filter> {x: 1/x <GT> 0}> INPUT", ROWS) as plan:
            with self.assertRaisesRegex(nfj.EvaluationError, "division by zero"):
                plan.run([1,0,2])


class BlockPlanTests(unittest.TestCase):
    def test_two_locals_and_exact_admission(self):
        source = """(
          total := 0;
          count := 0;
          for x in INPUT (total = total+x; count = count+1);
          {"total":total, "count":count}
        )"""
        bounds = nfj.analyze(source, ROWS)
        with nfj.compile(source, ROWS, max_output_bytes=bounds.output_bytes,
                         max_work=bounds.work) as plan:
            for xs in ([], [1, -2, 4], [999]*8):
                receipt = plan.measure(xs)
                self.assertEqual(receipt.value, {"total": sum(xs), "count": len(xs)})
                self.assertLessEqual(receipt.output_bytes, bounds.output_bytes)
                self.assertLessEqual(receipt.work, bounds.work)
        with self.assertRaises(nfj.BudgetExceeded):
            nfj.compile(source, ROWS, max_work=bounds.work-1)
        with self.assertRaises(nfj.BudgetExceeded):
            nfj.compile(source, ROWS, max_output_bytes=bounds.output_bytes-1)

    def test_nested_blocks_and_patterns(self):
        matrix = dict(ROWS, items=ROWS)
        src = "(s:=0; n:=0; for row in INPUT (for x in row (s=s+x; n=n+1)); [s,n])"
        with nfj.compile(src, matrix) as plan:
            for rows in ([], [[], []], [[3, -5], [], [42]], [[999]*8]*8):
                r = plan.measure(rows)
                self.assertEqual(r.value, [sum(map(sum, rows)), sum(map(len, rows))])
                self.assertLessEqual(r.work, plan.bounds.work)
                self.assertLessEqual(r.output_bytes, plan.bounds.output_bytes)
        fib = "([a,b]:=[0,1]; for _ in INPUT ([a,b]=[b,a+b]); a)"
        with nfj.compile(fib, ROWS) as p:
            self.assertEqual([p.run([0]*n) for n in range(9)], [0,1,1,2,3,5,8,13,21])
        with nfj.compile("([a,[b,c]]:=[INPUT,[3,4]]; [b,c]=[c,b]; a*b+c)", INT) as p:
            self.assertEqual(p.run(12), 51)

    def test_loop_local_and_budget(self):
        src = "(s:=0; for x in INPUT (twice:=x+x; s=s+twice); s)"
        with nfj.compile(src, ROWS) as p:
            self.assertEqual(p.run([2,3]), 10)
            self.assertEqual(p.run([]), 0)
        with self.assertRaises(nfj.Uncertified):
            nfj.compile("(x:=1; for y in INPUT (wrong=x+y); x)", ROWS)
        with self.assertRaises(nfj.BudgetExceeded):
            nfj.compile("(x:=0; for y in INPUT (x=[x,x]); x)", ROWS, max_output_bytes=1275)


class BuiltinFoldTests(unittest.TestCase):
    def test_curried_fold_and_budgets(self):
        src = "F:=Fold; ADD:={[a,x]:a+x}; SUM:=<F> ADD; 0 <SUM> INPUT"
        b = nfj.analyze(src, ROWS)
        self.assertEqual(b.output_bytes, 19)
        self.assertEqual(b.work_formula, str(b.work))
        with nfj.compile(src, ROWS, max_output_bytes=b.output_bytes, max_work=b.work) as plan:
            self.assertEqual(plan.run([]), 0)
            self.assertEqual(plan.run([1, -3, 4]), 2)
            self.assertLessEqual(plan.measure([999]*8).work, b.work)
        with self.assertRaises(nfj.BudgetExceeded):
            nfj.compile(src, ROWS, max_work=b.work-1)

    def test_inside_map_and_fold(self):
        matrix = dict(ROWS, items=ROWS)
        cases = [
            ("SUM:=<Fold> {[a,x]:a+x}; <<Map> {row:<SUM> [0,row]}> INPUT", [3,0,7]),
            ("<<Fold> {[total,row]: <<Fold> {[a,x]: a+x}> [total,row]}> [0,INPUT]", 10),
        ]
        for src, expected in cases:
            with nfj.compile(src, matrix) as plan:
                r = plan.measure([[1,2],[],[3,4]])
                self.assertEqual(r.value, expected)
                self.assertLessEqual(r.output_bytes, plan.bounds.output_bytes)
                self.assertLessEqual(r.work, plan.bounds.work)

    def test_substitution_and_dynamic_inputs(self):
        src = ("k:=2; total:=<<Fold> {[a,x]:a+k*x}> "
               "[1,<<Map> {x:x+1}> INPUT]; {\"score\":total}")
        with nfj.compile(src, ROWS) as p:
            self.assertEqual(p.run([1,2,3]), {"score":19})
        for src, expected in [
            ("<<Fold> {[a,x]:a-x}> [INPUT,[1,2,3]]", 4),
            ("<<Fold> {[a,x]:a:=3; a+x}> [0,[INPUT]]", 13),
            ("<<Fold> {[a,x]:a+x}> [INPUT,[]]", 10),
        ]:
            with nfj.compile(src, INT) as p:
                self.assertEqual(p.run(10), expected)

    def test_growing_results_and_refusal(self):
        src = "<<Fold> {[a,x]:[a,a]}> [0,INPUT]"
        with self.assertRaises(nfj.BudgetExceeded):
            nfj.compile(src, ROWS, max_output_bytes=1275)
        self.assertEqual(nfj.check_size(src, ROWS), 1276)
        with nfj.compile(src, ROWS) as p:
            self.assertEqual(p.measure([1]*8).output_bytes, 1276)
        for n in [300,4097]:
            with self.assertRaises(nfj.Uncertified):
                nfj.compile(src, dict(ROWS, maxItems=n))
        with self.assertRaises(nfj.Uncertified):
            nfj.compile("<<Fold> {[a,x]:{y:y}}> [0,INPUT]", ROWS)

    def test_native_agreement_and_errors(self):
        src = "REDUCE:=<Fold> {[a,x]:a*2-x}; <REDUCE> [-1,INPUT]"
        rng = random.Random(7)
        with nfj.compile(src, ROWS) as plan:
            for _ in range(20):
                data = [rng.randint(-90, 90) for _ in range(rng.randrange(9))]
                value = nfj.evaluate("INPUT:="+json.dumps(data)+";"+src)
                r = plan.measure(data)
                self.assertEqual(value, r.value)
                self.assertLessEqual(r.work, plan.bounds.work)
                self.assertLessEqual(r.output_bytes, plan.bounds.output_bytes)
        with nfj.compile("<<Fold> {[a,x]:a/x}> [1,INPUT]", ROWS) as p:
            with self.assertRaisesRegex(nfj.EvaluationError, "division by zero"):
                p.run([1,0,3])
            self.assertEqual(p.run([2]), 0.5)

    def test_invoice_summary(self):
        src, schema, data = example("11-line-totals", "summary.nfj")
        with nfj.compile(src, schema, max_output_bytes=247, max_work=29113) as plan:
            result = plan.measure(data)
            self.assertEqual(result.value, {"currency": "GBP", "totalCents": 6688})
            self.assertEqual(result.work, 349)
            self.assertEqual(plan.run(data*50)["totalCents"], 334400)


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
        with nfj.compile("Fold := {x:x}; <Fold> INPUT", INT) as p:
            self.assertEqual(p.run(123), 123)


if __name__ == "__main__":
    unittest.main()
