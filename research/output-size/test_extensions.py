"""Regression and differential checks for the extended byte analysis."""
import random
import unittest

from demo import compare_native, load
from size import check, decode, lower, run_core

TEXT = {"type": "string", "x-maxEncodedBytes": 32}
OPAQUE = {"x-maxEncodedBytes": 512}
INT = {"type": "integer", "x-maxEncodedBytes": 6}


def record(**props):
    return {"type": "object", "properties": props, "required": list(props),
            "additionalProperties": False}


class ExtensionTests(unittest.TestCase):
    def outputs(self, src, schema, inputs, bound=None):
        report, _ = check(src, schema)
        n = report["bound"]
        if bound is not None:
            self.assertEqual(n, bound)
        self.assertEqual(check(src, schema, n - 1, inputs)[1], [])
        gate, results = check(src, schema, n, inputs)
        self.assertTrue(gate["admitted"])
        for value, payload in zip(inputs, results, strict=True):
            self.assertLessEqual(len(payload), n)
            compare_native(src, schema, value, payload)
        return [decode(payload) for payload in results]

    def test_fixtures(self):
        for name, n in [("11-line-totals", 5300), ("12-region-routing", 136),
                        ("13-service-overlay", 201), ("14-tenant-gateway", 59)]:
            with self.subTest(case=name):
                src, schema, value, expected = load({"case": name})
                self.assertEqual(self.outputs(src, schema, [value], n), [expected])

    def test_signed_and_carry(self):
        for op, n in [("INPUT + 9", 8), ("INPUT - 9", 8), ("INPUT * INPUT", 13),
                      ("-INPUT", 7), ("INPUT / 7", 26), ("INPUT <GE> 0", 5),
                      ("INPUT != 0", 5), ("<Not> (INPUT == 0)", 5)]:
            with self.subTest(op=op):
                self.outputs(op, INT, [-99999, -1, 0, 999999], n)
        self.outputs("INPUT * INPUT", OPAQUE, [10**140 - 1, -(10**120), -0.25], 1025)
        self.outputs('<If> [true, INPUT, 2+2]', INT, [42], 6)

    def test_float_rendering(self):
        schema = {"type": "number", "x-maxEncodedBytes": 24}
        vals = [-0.0, 0, 5e-324, -5e-324, 0.00001, 1.1, -1.7976931348623157e308]
        self.outputs("INPUT / 1", schema, vals, 26)
        self.outputs("-INPUT", schema, vals, 26)
        self.outputs("INPUT * 0.5", schema, vals)
        self.outputs("INPUT + 0.25", schema, vals)
        self.assertEqual(check("1 / 0", INT)[0]["bound"], 26)
        with self.assertRaisesRegex(ValueError, "zero"):
            check("1 / 0", INT, inputs=[1])

    def test_integer_tag_checked_by_lean(self):
        for value in [False, "3", 1.75, {}, [], 1000000]:
            with self.assertRaisesRegex(ValueError, "input violates"):
                run_core("INPUT * INPUT", lower(INT), values=[value])

    def test_keys_and_fallback(self):
        src = '<{"x": "old", "x": 1, "y": "💡"}> INPUT'
        self.assertEqual(self.outputs(src, TEXT, ["x", "y"], 14), [1, "💡"])
        with self.assertRaises(ValueError):
            check(src, TEXT, inputs=["miss"])
        src = '<{"x": "old", "x": 1, k:k}> INPUT'
        self.assertEqual(self.outputs(src, TEXT, ["x", "miss", "💡"], 32), [1, "miss", "💡"])
        self.outputs('(<{"a": 123, "b": 41, k: 1}> INPUT) * 11', TEXT, ["a", "b", "c"], 6)
        self.outputs('<<INPUT> "path"> "name"', OPAQUE, [{"path":{"name":"n"}}], 512)
        self.outputs('<{"first": 12, "second": "abc"}> <If> [INPUT, "first", "second"]',
                     {"type": "boolean"}, [True, False], 5)

    def test_keys_contract(self):
        src = '<Keys> INPUT'
        props = record(z=INT, a=TEXT)
        # The host normalizes closed records into schema order.
        self.assertEqual(self.outputs(src, props, [{"a":"x", "z":1}]), [["z", "a"]])
        values = [{}, {'"':1, '💡':[], '\n':0}]
        self.assertEqual(self.outputs(src, OPAQUE, values, 512), [list(v) for v in values])
        program = '<Join> ["|", <Keys> {"z":INPUT, "a":0, "z":1}]'
        self.assertEqual(self.outputs(program, INT, [0]), ["z|a"])
        report, out = check(program, INT, inputs=[0], work=True)
        self.assertEqual(out, [b'"z|a"'])
        self.assertLessEqual(report["actualWork"][0], report["workBound"])

    def test_join_contract(self):
        strings = {"type":"array", "maxItems":3,
                   "items":{"type":"string", "x-maxEncodedBytes":8}}
        src = '<Join> ["/", INPUT]'
        inputs = [[], ["one"], ["a", "b"], ["123456"] * 3]
        self.assertEqual(self.outputs(src, strings, inputs, 39), ["/".join(x) for x in inputs])
        report, out = check(src, strings, 39, inputs, work_limit=68)
        self.assertEqual([decode(p) for p in out], ["/".join(x) for x in inputs])
        self.assertEqual(report["workBound"], 68)
        self.assertEqual(report["actualWork"], [19, 31, 41, 68])
        for size, work in ((38, 68), (39, 67)):
            low, out = check(src, strings, size, inputs, work_limit=work)
            self.assertEqual((low["admitted"], low["actualWork"], out), (False, [], []))

    def test_repeated_and_escaped_separators(self):
        # Generic binary arithmetic cannot pay for the repeated separator.
        src = 'J := Join; <J> [INPUT, ["", "", "", ""]]'
        inputs = ["", "x" * 30, '💡\n"\\']
        self.assertEqual(self.outputs(src, TEXT, inputs, 144), [x * 3 for x in inputs])
        src = '<Join> [INPUT, ["💡", "a", "λ"]]'
        report, out = check(src, TEXT, inputs=inputs, work=True)
        for x, raw, work in zip(inputs, out, report["actualWork"], strict=True):
            self.assertEqual(decode(raw), x.join(["💡", "a", "λ"]))
            self.assertLessEqual(len(raw), report["bound"])
            self.assertLessEqual(work, report["workBound"])
            compare_native(src, TEXT, x, raw)

    def test_keys_and_join_errors(self):
        # Valid bounds still allow a type error. The meter charges failed calls.
        for src, msg in (('<Keys> [INPUT]', "Keys expects"),
                         ('<Join> ["", [INPUT, 1]]', "Join expects"),
                         ('<Join> [false, []]', "Join expects")):
            with self.subTest(src=src), self.assertRaisesRegex(ValueError, msg + ".*work units"):
                check(src, TEXT, inputs=["a"], work=True)
        # Join needs a pair, Keys needs plain data and Map needs an array shape.
        for src in ('<Join> INPUT', '<Keys> {"x": INPUT, k:k}', '<<Map> {x:x}> <Keys> INPUT'):
            for work in (False, True):
                with self.subTest(src=src, work=work), self.assertRaisesRegex(ValueError, "uncertified"):
                    check(src, OPAQUE, work=work)
        for name in ("Keys", "Join"):
            src = f"{name} := {{x:x}}; <{name}> INPUT"
            self.assertEqual(check(src, TEXT, inputs=["a"], work=True)[1], [b'"a"'])

    def test_merge_order_and_projection(self):
        src = ('A := {"a":{"lost": 1}, "a":{"x":0}, "z": 4}; '
               'B := {"a":{"c":1}, "a":{"d":3}}; A <Merge> B')
        expected = {"a": {"x": 0, "c": 1, "d": 3}, "z": 4}
        self.assertEqual(self.outputs(src, INT, [0], 39), [expected])
        self.outputs('<<({"nested":{"keep": INPUT}} <Merge> {"nested":{"add": 99}})> "nested"> "keep"',
                     INT, [999999], 6)
        self.outputs('{"x":"much longer"} <Merge> {"x":1}', INT, [1], 8)
        self.outputs('{} <Merge> {}', INT, [0], 2)
        self.outputs('{"key":[1,2,3]} <Merge> {"key":[]}', INT, [1], 11)
        self.outputs('{"x":{"a":1}} <Merge> {"x":false}', INT, [1], 12)

    def test_opaque_merge(self):
        src = '(<INPUT> "a") <Merge> (<INPUT> "b")'
        schema = record(a=OPAQUE, b=OPAQUE)
        self.outputs(src, schema, [{"a":{"💡":{"left":1}}, "b":{"💡":{"right":2}}},
                                   {"a":{}, "b":{}}, {"a":{"a":1}, "b":{"a":None}}], 1024)
        self.outputs('INPUT <Merge> {}', OPAQUE, [{"x":3}], 514)

    def test_many_nested_overlays(self):
        rng = random.Random(20261225)

        def obj(d):
            return {k: obj(d-1) if d and rng.randrange(2) else rng.choice([0, False, "💡", [], [3]])
                    for k in rng.sample(["name", "x", "λ"], rng.randrange(4))}

        def merged(x, y):
            if isinstance(x, dict) and isinstance(y, dict):
                return {**x, **{k: merged(x.get(k), v) for k, v in y.items()}}
            return y

        rows = [{"a":obj(3), "b":obj(3)} for _ in range(200)]
        cap = {"x-maxEncodedBytes": 4096}
        report, out = check('(<INPUT> "a") <Merge> (<INPUT> "b")', record(a=cap,b=cap), inputs=rows)
        for row, payload in zip(rows, out, strict=True):
            self.assertLessEqual(len(payload), report["bound"])
            self.assertEqual(decode(payload), merged(row["a"], row["b"]))


if __name__ == "__main__":
    unittest.main()
