import json
import random
import subprocess
import sys
import unittest
from pathlib import Path

from demo import EXAMPLES, load, read, witness
from size import check, decode, lower, run_core

ANY = {"x-maxEncodedBytes": 4096}
SHORT = {"type": "string", "x-maxEncodedBytes": 32}
ROWS = {"type": "array", "items": SHORT, "maxItems": 50}


class SizeTests(unittest.TestCase):
    def test_orders_threshold(self):
        c = read(EXAMPLES/"cases.json")[0]
        src, sch, _, _ = load(c)
        q = 262144
        r, _ = check(src, sch, q)
        self.assertEqual(r["suggestions"], [dict(parameter="INPUT.items.maxItems", current=100, suggested=84)])
        for n, exact in [(0,2), (1,3095), (84,259980), (85,263075), (100,309500)]:
            sch["properties"]["items"]["maxItems"] = n
            data = witness(c["case"], sch)
            rep, outs = check(src, sch, inputs=[data])
            self.assertEqual(rep["bound"], exact)
            self.assertEqual(len(outs[0]), exact)
            self.assertEqual(check(src, sch, q)[0]["admitted"], n <= 84)

    def test_native_input_guard(self):
        # Bypass all Python-side schema validation deliberately.
        for val in [["x"*31], ["a"]*51, {}, "x"]:
            with self.assertRaisesRegex(ValueError, "input violates"):
                run_core("INPUT",lower(ROWS),values=[val])
        with self.assertRaisesRegex(ValueError, "input violates"):
            run_core("INPUT",["object",[["k",["fixed",2]]]],values=[{"j":1}])

    def test_empty_and_escapes(self):
        for value in ["", "🥕", "𝄞", "\u0000", "\b", '"\n\\', "Zoë", "ខ្មែរ", [], {}, {"🦓":[]}, -12, 0.5, False, None]:
            payload = json.dumps(value, ensure_ascii=True).encode("ascii")
            s = {"x-maxEncodedBytes":len(payload)}
            r, outs = check("INPUT", s, len(payload), [value])
            self.assertEqual(outs, [payload])
            self.assertTrue(r["admitted"])
            with self.assertRaises(ValueError):
                check("INPUT", {"x-maxEncodedBytes":len(payload)-1}, inputs=[value])

    def test_string_and_key_width(self):
        src = '{"🚲": INPUT, "line\\n": "ñ", "empty": [{}, []]}'
        r, out = check(src, {"type":"string","maxLength":1}, inputs=["🚲"])
        self.assertEqual(r["bound"], len(out[0]))
        self.assertEqual(decode(out[0])["🚲"],"🚲")
        obj = {"type":"object","properties":{"🚲":SHORT},"required":["🚲"],"additionalProperties":False}
        r, out = check('<INPUT> "🚲"', obj, inputs=[{"🚲":"bike"}])
        self.assertEqual(out, [b'"bike"'])
        with self.assertRaises(ValueError):
            check("INPUT", {"type":"string","maxLength":1}, inputs=["ab"])

    def test_shadow_and_last_key(self):
        r, out = check('let x = INPUT in [x, (let x = "a" in x)]', SHORT, inputs=["z"])
        self.assertEqual(decode(out[0]), ["z","a"])
        self.assertEqual(r["bound"], 39)
        r, out = check('<{"x": "first", "x": INPUT}> "x"', SHORT, inputs=["last"])
        self.assertEqual(r["bound"], 32)
        self.assertEqual(out, [b'"last"'])

    def test_higher_order(self):
        src = 'TWICE = {$f: {$x: <$f> <$f> $x}}; DUP = {x: [x,x]}; <<TWICE> DUP> INPUT'
        r, out = check(src, SHORT, inputs=["x"*30])
        self.assertEqual(len(out[0]), r['bound'])
        self.assertEqual(r["bound"], 140)

    def test_lazy_branch_and_language_error(self):
        src = '<If> [INPUT, {"ok": true}, []]'
        r, out = check(src, {"type":"boolean"}, inputs=[True, False])
        self.assertEqual(out, [b'{"ok": true}', b'[]'])
        self.assertEqual(r["bound"],12)
        src = '<If> [1 / 0 == 0, "yes", "no"]'
        self.assertTrue(check(src, ANY, 6)[0]["admitted"])
        with self.assertRaisesRegex(ValueError,"zero"):
            check(src, ANY, 6,[1])

    def test_pessimistic_branch(self):
        # A failed conservative check does not establish actual overflow.
        r, out = check('<If> [true, 1, "wide"]',ANY,1,["hi"])
        self.assertFalse(r["admitted"])
        self.assertEqual(out, [])

    def test_refusals(self):
        for src in ["{x:x}", '<{"present": 1}> "missing"', "UNKNOWN", "INPUT = 1; INPUT",
                    "{$x: <$x> $x}", '<<Map> {x:x}> [1,2]', '<If> [true, INPUT, {x:x}]']:
            with self.subTest(src=src), self.assertRaises(ValueError):
                check(src,ANY)
        with self.assertRaises(ValueError):
            check('{"nest": INPUT}',ANY,fuel=1)

    def test_fail_closed_schema(self):
        for sch in [{"type":"array","items":SHORT}, {"type":"object","properties":{}},
                    {"x-maxEncodedBytes":-1}, {"x-maxEncodedBytes": True},
                    {"type":"boolean","unexpected":1}, {"type":"string","maxLength":-1}]:
            with self.assertRaises(ValueError):
                lower(sch)
        with self.assertRaises(ValueError):
            decode('{"a":2,"a":22}')
        with self.assertRaises(ValueError):
            check("INPUT",{"type":"integer","x-maxEncodedBytes":6},inputs=[True])

    def test_random_arrays(self):
        rng = random.Random(371)
        values = [["".join(rng.choices('a名🙂"\\\n', k=rng.randrange(6)))
                   for _ in range(rng.randrange(10))] for _ in range(200)]
        schema = {"type":"array","maxItems":9,"items":{"type":"string","maxLength":5}}
        r, outs = check('<<Map> {x: {"copy": [x,x], "done": true}}> INPUT',schema,inputs=values)
        for value, out in zip(values,outs,strict=True):
            self.assertLessEqual(len(out),r["bound"])
            self.assertEqual(decode(out),[{"copy":[x,x],"done":True} for x in value])

    def test_cli(self):
        d = EXAMPLES/"01-orders"
        args = [sys.executable, str(Path(__file__).with_name("size.py")),
                d/"transform.nfj", d/"schema.json", "--input",d/"input.json"]
        p = subprocess.run(args+["--limit","262144"], capture_output=True)
        self.assertEqual((p.returncode,p.stdout),(1,b""))
        self.assertIn(b"84",p.stderr)
        p = subprocess.run(args+["--limit","309500"],capture_output=True,check=True)
        self.assertEqual(decode(p.stdout),read(d/"expected.json"))
        p = subprocess.run(args+["--limit","-1"],capture_output=True)
        self.assertEqual((p.returncode,p.stdout),(2,b""))


if __name__ == '__main__':
    unittest.main()
