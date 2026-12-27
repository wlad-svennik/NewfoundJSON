# Copyright (c) 2026 R. Gutin
# SPDX-License-Identifier: BSD-3-Clause

"""Regression tests for the parser, the two static checks, evaluation and the CLI."""

import json
from pathlib import Path
import subprocess
import sys
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import NewfoundJSON as nj  # noqa: E402


def render(src, **options):
    """Require a JSON result, not a residual expression."""
    return json.loads(nj.fmt(nj.run(src, **options)))


class CallbackAndFilterTests(unittest.TestCase):
    def test_callback_result(self):
        self.assertEqual(render('AT1 := {$f: {<$f> 1}}; <AT1> {x:x+1}'), 2)
        self.assertEqual(render('$f:={x:[x,x]}; [{<$f> 1},{<$f> 2}]'), [[1,1],[2,2]])
        self.assertEqual(render('$f:={x:{"":x}}; y:={<$f> 3}; y'), {"":3})
        self.assertEqual(render('$f:={x:x*2}; (a:={<$f> 2}; a={<$f> a}; a)'), 8)
        self.assertEqual(nj.fmt(nj.run('{$f: {<$f> 1}}')), '{$f: {<$f> 1}}')

    def test_braces_and_patterns(self):
        self.assertEqual(render('[{}, {1}, {-2}, {"k"}, {true}, {null}, {[]}, {{}}]'),
                         [{},1,-2,"k",True,None,[],{}])
        self.assertEqual(render('x:=2; [{x}, {[x]}, {[[x,x]]}, {x+1}, {y:=x; y}]'),
                         [2,[2],[[2,2]],3,2])
        self.assertEqual(render('<{[x,[y]]: {x+y}}> [1,[2]]'), 3)
        self.assertEqual(render('<{"x":1,k:{k}}> "other"'), "other")
        self.assertEqual(render('box:=3; {{"r":box}}'), {"r":3})
        for src in ('{1,2}', '{a:}', '{"k":1,2}', '{[x]:}', '{[1,2}:0}', '{1'):
            with self.subTest(src=src), self.assertRaises(nj.SyntaxErr):
                nj.run(src)

    def test_guard_is_local_and_recursive(self):
        for expr in ('{x:x}', '[1,{x:x}]', '{"k":[Map]}', '{"x":1,k:k}', '<Filter> Not'):
            src = 'AT1:={$f:{<$f> 1}}; <AT1> {n:' + expr + '}'
            nj.run(src, check_only=True)
            with self.subTest(expr=expr), self.assertRaisesRegex(nj.EvalErr, "finitary"):
                nj.run(src)
        for src in ('{$f:<$f> 1}', '$f:={n:n}; <$f> 1', '{$x:{<$x> $x}}'):
            with self.assertRaises(nj.StratErr):
                nj.run(src)
        with self.assertRaises(nj.PurityErr):
            nj.run('{x:={z:z}; x}')
        with self.assertRaises(nj.SandboxErr):
            nj.run('{$f:{<$f> 1}}', sandbox=True)
        self.assertEqual(render('<If> [true,2,{{x:x}}]'), 2)

    def test_stable_filter(self):
        self.assertEqual(render('<<Filter> {x:x <GT> 0}> [3,0,3,-2,4]'), [3,3,4])
        self.assertEqual(render('<<Filter> {x:1/0}> []'), [])
        self.assertEqual(render('<<Filter> {"ok":true,k:false}> ["ok","no","ok"]'), ["ok","ok"])
        self.assertEqual(render('<<Filter> {[x,y]:x==y}> [[1,2],[2,2]]'), [[2,2]])
        self.assertEqual(render('a:=<<Filter> Not> [false,true]; a'), [False])
        self.assertEqual(render('<<Filter> {n:n <GE> 0}> [0,-1]', sandbox=True), [0])
        self.assertEqual(render('Filter:={x:x+1}; <Filter> 41'), 42)
        self.assertEqual(nj.fmt(nj.run('Filter:={x:x}; {y:<Filter> y}')), '{y: <Filter> y}')

    def test_filter_composition(self):
        self.assertEqual(render('POS:=<Filter> {x:x <GT> 0}; <<Map> POS> [[1,-1],[],[-2,3]]'),
                         [[1],[],[3]])
        self.assertEqual(render('$p:={n:n <GT> 1}; {<<Filter> $p> [0,2,1,3]}'), [2,3])
        self.assertEqual(render('<<Fold> {[s,x]:s+x}> [0,<<Filter> {n:n <GT> 0}> [-3,1,2]]'),3)
        self.assertEqual(render('<<<Fold> {[$a,$x]:$x}> [Not,<<Filter> {$f:{<$f> 1}}> '
                                '[{n:n==1},{n:n==0}]]> 1'), True)

    def test_filter_failures(self):
        for src in ('<Filter> 3', '<<Filter> Not> 3', '<<Filter> {n:1}> [1]',
                    '<<Filter> {x:null}> [1]', '<<Filter> {x:{z:z}}> [1]',
                    '<<Filter> {x:1/x}> [0]'):
            with self.subTest(src=src), self.assertRaises(nj.EvalErr):
                nj.run(src)
        with self.assertRaises(nj.PurityErr):
            nj.run('x:=<<Filter> {$f:true}> [{n:n}]; x')
        with self.assertRaises(nj.BudgetErr):
            nj.run('<<Filter> {n:false}> [1,2,3,4,5]', budget=nj.Budget(max_steps=16))


class KeysAndJoinTests(unittest.TestCase):
    def test_explicit_keys_have_first_insertion_order(self):
        self.assertEqual(render('<Keys> {}'), [])
        self.assertEqual(render(r'<Keys> {"z":1, "":2, "a":3, "\u007a":4, "A":5}'),
                         ["z", "", "a", "A"])
        self.assertEqual(render('<Keys> ({"b":0,"a":1} <Merge> {"b":2,"c":3})'),
                         ["b", "a", "c"])
        # Explicit values are evaluated. The fallback is never called.
        self.assertEqual(render('<Keys> {"x":Map, "y":{z:z}, k:1/0}'), ["x", "y"])
        with self.assertRaisesRegex(nj.EvalErr, "division by zero"):
            nj.run('<Keys> {"x":1/0, "x":1}')

    def test_join_strict_strings(self):
        self.assertEqual(render('<Join> ["-", []]'), "")
        self.assertEqual(render('<Join> ["-", ["only"]]'), "only")
        self.assertEqual(render('"|" <Join> ["","a",""]'), "|a|")
        self.assertEqual(render('<Join> ["", ["α", "β", "🥝"]]'), "αβ🥝")
        self.assertEqual(render(r'<Join> ["\u0000", ["a\n", "\t", "b"]]'), "a\n\0\t\0b")
        self.assertEqual(render('if false (<Join> ["-", [null]]) else ("ok")'), "ok")

    def test_calls_in_composition_and_higher_order_positions(self):
        self.assertEqual(render('K := Keys; J := Join; <J> ["/", <K> {"d":0,"e":1}]'), "d/e")
        self.assertEqual(render('ks := <<Map> Keys> [{"a": Map}, {"b": 2, k:k}]; ks'),
                         [["a"], ["b"]])
        self.assertEqual(render('js := <<Map> Join> [["-", ["a","b"]], ["/", []]]; js'),
                         ["a-b", ""])
        self.assertEqual(render('s := <<Fold> Join> [",", [["a","b"], ["x","y"]]]; s'), "xa,by")
        self.assertEqual(render('<{$obj: names := <Keys> $obj; names}> {"a":Map}'), ["a"])
        self.assertEqual(render('<{$pair: name := <Join> $pair; name}> ["-",["a","b"]]'), "a-b")

    def test_wrong_shapes_fail_at_runtime(self):
        for arg in ("[]", "true", "0", "null", '"a"', "{x:x}", "Map"):
            with self.subTest(arg=arg), self.assertRaisesRegex(nj.EvalErr, "Keys"):
                nj.run("<Keys> " + arg)
        for arg in ('[]', '[""]', '["",[],1]', 'true', '{}', '["","x"]', '[1,[]]',
                    '[null,[]]', '["-",[1]]', '["", ["a",false]]', '["", [null]]',
                    '["", [Map]]', '["", [[]]]', '["", [{}]]'):
            with self.subTest(arg=arg), self.assertRaisesRegex(nj.EvalErr, "Join"):
                nj.run("<Join> " + arg)
        for src in ('<Keys> []', '<Join> [0,[]]'):
            self.assertIsNone(nj.run(src, check_only=True))

    def test_globals_can_shadow_the_primitives(self):
        self.assertEqual(render('Keys := <Keys> {"a":1, "b":2}; Join := <Join> ["/",Keys]; Join'),
                         "a/b")
        self.assertEqual(render('K := Keys; J := Join; Keys := {x:x+1}; Join := {x:x*2}; '
                                '[<J> ["", <K> {"ok":1}], <Keys> 1, <Join> 5]'), ["ok", 2, 10])
        for name in ("Keys", "Join"):
            with self.subTest(name=name), self.assertRaises(nj.StratErr):
                nj.run(f"{name} := 0; {name} := 1; {name}")

    def test_check_purity_of_arguments_and_shadowed_names(self):
        for src in ('x := Keys; x', 'x := Join; x', '<Keys> {"k": <{x:x}> Map}',
                    '<Join> ["", [<{x:x}> Map]]', 'Keys := {x: Map}; k := <Keys> {}; k',
                    'Join := {x: Map}; s := <Join> ["",[]]; s'):
            with self.subTest(src=src), self.assertRaises(nj.PurityErr):
                nj.run(src, check_only=True)

    def test_open_calls_can_be_substituted(self):
        for name in ("Keys", "Join"):
            term = nj.App(nj.Var(name, is_global=True), nj.Var("arg"))
            self.assertEqual(nj.eval_expr(term), term)

    def test_budget_counts_nodes_and_traversal(self):
        for src, limits, message in (
            ('<Keys> {"a":1,"b":2}', {"max_steps": 6}, "step budget"),
            ('<Keys> {"a":1,"b":2}', {"max_alloc_nodes": 5}, "allocation budget"),
            ('<Keys> {"a":1,"b":2}', {"max_output_nodes": 2}, "output size"),
            ('<Join> ["",["a","b"]]', {"max_steps": 8}, "step budget"),
            ('<Join> ["",["a","b"]]', {"max_alloc_nodes": 6}, "allocation budget"),
        ):
            with self.subTest(src=src, limits=limits), self.assertRaisesRegex(nj.BudgetErr, message):
                nj.run(src, sandbox=True, budget=nj.Budget(**limits))

    def test_budget_counts_cumulative_utf8_payloads(self):
        for src, size in (
            ('<Keys> {"é":1,"雪":2,"é":3}', 5),
            ('<Join> ["🥝", ["a", "", "b"]]', 10),
            ('<Join> ["+", <Keys> {"a":1, "b":2}]', 5),
            ('s := "x"; for n in [1,2,3,4] (s = <Join> ["", [s,s]]); s', 30),
        ):
            with self.subTest(src=src):
                b = nj.Budget(max_string_bytes=size)
                nj.run(src, sandbox=True, budget=b)
                self.assertEqual(b.string_bytes, size)
                with self.assertRaisesRegex(nj.BudgetErr, "string budget"):
                    nj.run(src, sandbox=True, budget=nj.Budget(max_string_bytes=size - 1))
        self.assertEqual(render('<Join> ["unused", []]', budget=nj.Budget(max_string_bytes=0)), "")


class LexerAndParserTests(unittest.TestCase):
    def test_token_classes_and_positions(self):
        src = 'A = [x, $f, "a--b", true, null, 2e-1]; -- ignored\nA != -1'
        tokens = nj.lex(src)
        self.assertEqual(
            [t.kind for t in tokens],
            ["UPPER", "=", "[", "LOWER", ",", "STRAT", ",", "STRING", ",",
             "BOOL", ",", "NULL", ",", "NUM", "]", ";", "UPPER", "OP", "OP", "NUM", "EOF"],
        )
        for t in tokens:
            self.assertEqual(src[t.pos:t.pos + len(t.text)], t.text)

    def test_comment_line_endings(self):
        # Reading a file in Python can already have converted CR to LF.
        for end in ("\n", "\r", "\r\n"):
            with self.subTest(end=end):
                self.assertEqual(render('1 + -- ignored' + end + '2'), 3)
        self.assertEqual(render('"--\\r"'), "--\r")

    def test_checker_and_evaluator_see_same_lambda(self):
        src = '--\r{z:\n<{$x:[$x,$x]}>0\n--\r}\n'
        self.assertIsInstance(nj.run(src), nj.Lam)

    def test_json_round_trip(self):
        src = r'{"data":[-3,2.5e-4,null,true,false,[],{}],"k\"y":"\u2603\n--"}'
        self.assertEqual(render(src), json.loads(src))

    def test_unicode_surrogate_escapes(self):
        self.assertEqual(render(r'<Keys> {"\ud83e\udd5d":0,"🥝":1,"\\ud800":2}'),
                         ["🥝", r"\ud800"])
        self.assertEqual(render(r'<Join> ["\ud83e\udd5d", ["a","b"]]'), "a🥝b")
        for src in (r'<Keys> {"\ud800":0}', r'<Join> ["\udfff", []]',
                    r'"\ud800\u0041"', r'<Join> ["", ["\ud800","\udc00"]]'):
            for check in (False, True):
                with self.subTest(src=src, check=check), self.assertRaisesRegex(
                    nj.SyntaxErr, "unpaired Unicode surrogate"
                ):
                    nj.run(src, check_only=check)
        for action in (nj.run, nj.format_nfj):
            with self.assertRaisesRegex(nj.SyntaxErr, "unpaired Unicode surrogate"):
                action('"\ud800"', budget=nj.Budget())

    def test_syntax_errors_use_language_exceptions(self):
        for src in ("@", "$Bad", "01", "[1,]", '{"a":1,}', r'"\q"', r'{"\q":1}',
                    "1e999", "1 == 1 == 1", "X := 1", "X = 1; X", "Map := 2; Map", "{[x,]: x}"):
            with self.subTest(src=src), self.assertRaises(nj.SyntaxErr):
                nj.run(src, check_only=True)

    def test_infix_desugars_to_a_pair(self):
        parse = lambda src: nj.Parser(nj.lex(src)).parse_program().expr
        self.assertEqual(parse("a <F> b"), parse("<F> [a, b]"))

    def test_prefix_calls_associate_to_the_right(self):
        def parse(src):
            return nj.Parser(nj.lex(src)).parse_program().expr

        expected = nj.App(nj.Var("f"), nj.App(nj.Var("g"), nj.Var("x")))
        for src in ("<f> <g> x", "<f><g>x", "<f> (<g> x)"):
            with self.subTest(src=src):
                self.assertEqual(parse(src), expected)
                self.assertEqual(nj.fmt(parse(src)), "<f> <g> x")
        self.assertNotEqual(parse("<<f> g> x"), expected)
        self.assertEqual(parse("<f> <g> <h> x"), parse("<f> (<g> (<h> x))"))
        for src in ("<<f> g> x", "<f> <g> (x + y)", "<f> <g> -x"):
            self.assertEqual(nj.fmt(parse(src)), src)
            self.assertEqual(parse(nj.fmt(parse(src))), parse(src))

    def test_prefix_calls_bind_more_tightly_than_infix_operators(self):
        defs = "F := {x: x*2}; G := {x: x+1}; SUB := {[a,b]: a-b}; "
        self.assertEqual(render(defs + "<F> <G> 20", sandbox=True), 42)
        self.assertEqual(render(defs + "<F> <G> 20 + 1"), 43)
        self.assertEqual(render(defs + "<F> <G> (20 + 1)"), 44)
        self.assertEqual(render(defs + "<F> <G> 20 <SUB> 2 <SUB> 1"), 39)

    def test_chained_local_object_lookups(self):
        src = '<{[f,g,x]: <f> <g> x}> [{"Grace":"Edsger"}, {"Ada":"Grace"}, "Ada"]'
        self.assertEqual(render(src, sandbox=True), "Edsger")

    def test_precedence_and_associativity(self):
        self.assertEqual(render("10-3-2 + 3*4 / -2"), -1)
        self.assertTrue(render("true <Or> false <And> false"))
        self.assertTrue(render("1 + 2 * 3 <GE> 7 <And> 1 != 2"))
        self.assertEqual(render("SUB := {[a,b]: a-b}; 3 * 5 <SUB> 2"), 9)

    def test_adjacent_negations_do_not_print_as_a_comment(self):
        src = "{x: - -x}"
        printed = nj.fmt(nj.run(src))
        self.assertEqual(render(f"<{printed}> 4"), 4)


class LetTests(unittest.TestCase):
    def test_bindings_desugar_to_existing_applications(self):
        def parse(src):
            return nj.Parser(nj.lex(src)).parse_program().expr

        for src, expanded in (
            ("x := 2 + 3; x*x", "<{x: x*x}> (2 + 3)"),
            ("$x := 1; $x", "<{$x: $x}> 1"),
            ("x:=1; y:=x+1; x+y", "<{x: <{y: x+y}> (x+1)}> 1"),
            ("[x,y]:=[3,4]; x-y", "<{[x,y]: x-y}> [3,4]"),
        ):
            with self.subTest(src=src):
                self.assertEqual(parse(src), parse(expanded))
                self.assertEqual(render(src), render(expanded))

    def test_sequential_scope_shadowing_and_global_delimiters(self):
        src = """
            BASE := (x := 3; y := x + 1; x*y);
            x := BASE;
            x = x + 1;
            z := (y := x; x := 2; y*x);
            [x, z, (x := 0; x), x]
        """
        self.assertEqual(render(src), [13, 26, 0, 13])
        self.assertEqual(render("<{x: x:=x+1; x}> 5"), 6)
        self.assertEqual(render("x:=1; [(x:=2; x), x]"), [2, 1])

    def test_simultaneous_patterns_see_outer_values(self):
        self.assertEqual(render("x:=3; y:=4; [x,y]=[y,x]; [x,y]"), [4, 3])
        self.assertEqual(render("[a,[b,c]]:=[2,[3,4]]; d:=b+c; a*d"), 14)
        self.assertEqual(render('[$f,x]:=[{n:n+1},41]; {"answer": <$f> x}'), {"answer": 42})
        self.assertEqual(render("p:=[3,4]; [x,y]:=p; x*x+y*y"), 25)

    def test_body_extent_and_contextual_keywords(self):
        self.assertEqual(render("2 * (x:=3; x+4)"), 14)
        self.assertEqual(render("<{x:x*2}> (x:=3; x+4)"), 14)
        self.assertEqual(render("<($f:={x:x+1}; $f)> 41"), 42)
        self.assertEqual(render('<{"k":0, k: v:=k; v}> "a"'), "a")
        self.assertEqual(render('<{[let,in]: [in,let]}> [1,2]'), [2, 1])
        self.assertEqual(render('let := 10; in := 20; let + in'), 30)
        self.assertEqual(render('inlet := "let; in"; -- in ;\ninlet'), "let; in")

    def test_optional_semicolons_and_formatter_canonicalization(self):
        no_semis = (
            "A := 10 -- ten\n"
            "B := A +\n"
            "    5\n"
            "F := {x:\n"
            "    y := x * 2\n"
            "    if y <GT> 20 (\n"
            "        y = y + 1\n"
            "    )\n"
            "    y\n"
            "}\n"
            "res := (\n"
            "    acc := 0\n"
            "    for v in [A, B] (\n"
            "        acc = acc + (<F> v)\n"
            "    )\n"
            "    -acc\n"
            ")\n"
            "[res, res == -51]\n"
        )
        self.assertEqual(render(no_semis), [-51, True])
        formatted = nj.format_nfj(no_semis)
        self.assertEqual(nj.format_nfj(formatted), formatted)
        self.assertIn("A := 10; -- ten\n", formatted)
        self.assertEqual(render(formatted), [-51, True])

    def test_step_boundaries_before_calls_and_negation(self):
        for source, expected in (
            ("x := 1\n<LT> [x,2]", True),
            ("X := 1 -- comment\n<LT> [X,2]", True),
            ('cfg := {"port":80}\n<Merge> [cfg,{"tls":true}]', {"port":80,"tls":True}),
            ("x := 10\n-x", -10),
            ("x := 10 -\n2\nx", 8),
            ("x := 10\n+ 2\nx", 12),
            ("x := (10\n- 2)\nx", 8),
            ("x := 0; if true (x = 3\n+ 1) else (x = 0)\n-x", -4),
            ("x := 0; if false () else (x = 3)\n-x", -3),
            ("x := 0; if true (x = 1) else (x = 2)\n<LT> [x,2]", True),
            ('<if true ({"k": 42}) else ({"k": 1})\n> "k"', 42),
        ):
            with self.subTest(source=source):
                self.assertEqual(render(source), expected)
                formatted = nj.format_nfj(source)
                self.assertEqual(render(formatted), expected)
                self.assertEqual(nj.format_nfj(formatted), formatted)

    def test_binding_errors_are_static(self):
        for src in (
            "x:=x; x", "x:=y; y:=1; x", "[x,y]:=[1,x]; y",
            "[x,[y,x]]:=[1,[2,3]]; x", "[(x:=3; x), x]",
            "$x:=1; {y:$x}", "$f:={n:n+1}; <$f> 41",
            "$x:=1; y:={z:$x}; y", "X:=(x:=Y; x); Y:=1; X",
        ):
            with self.subTest(src=src), self.assertRaises(nj.StratErr):
                nj.run(src, check_only=True)
        for src in ("x:={n:n}; x", "[x,$f]:=[{n:n},1]; x"):
            with self.subTest(src=src), self.assertRaises(nj.PurityErr):
                nj.run(src, check_only=True)

    def test_pattern_mismatch_and_eager_binding(self):
        for src in ("[x,y]:=[1]; x", "[x,y]:=1; 0", "unused:=1/0; 42"):
            with self.subTest(src=src):
                self.assertIsNone(nj.run(src, check_only=True))
                with self.assertRaises(nj.EvalErr):
                    nj.run(src)
        self.assertEqual(render("<If> [true,42,(x:=1/0; x)]"), 42)

    def test_malformed_bindings(self):
        for src in (
            "let x = 1 in x", "x := 1", "x :=", "x := ; 0", "(x := 1 x)",
            "[] := [] ; 1", "[x,] := [1]; x",
            "x:=1;", "x:=1;; y:=2; y", "x:=1, y:=2; y",
        ):
            with self.subTest(src=src), self.assertRaises(nj.SyntaxErr):
                nj.run(src, check_only=True)

    def test_token_checker_and_sandbox(self):
        src = "x:=3; [y,z]:=[x,4]; y*z"
        nj.check_stratified(nj.lex(src))
        nj.check_stratified(nj.lex(src)[:-1])
        with self.assertRaisesRegex(nj.StratErr, "pos 3: unbound local"):
            nj.check_stratified(nj.lex("x:=x; x"))
        self.assertEqual(render(src, sandbox=True), 12)
        with self.assertRaises(nj.SandboxErr):
            nj.run("$x:=1; $x", sandbox=True, check_only=True)

    def test_readme_local_bindings(self):
        doc = (ROOT / "README.md").read_text(encoding="utf-8")
        section = doc.split("## Local bindings\n", 1)[1].split("\n## ", 1)[0]
        sequential, swap, mixed = [
            block.split("```", 1)[0] for block in section.split("```text\n")[1:]
        ]
        self.assertEqual(render(sequential), {"host": "localhost", "port": 443, "tls": True})
        self.assertEqual(render(swap), [4, 3])
        self.assertEqual(render(mixed), {"answer": 42})


class StratificationTests(unittest.TestCase):
    def test_prefix_chain_preserves_binding_levels(self):
        self.assertEqual(render('''COMPOSE := {[$f,$g]: {$x: <$f> <$g> $x}};
            <<COMPOSE> [{n: n*2}, {n: n+1}]> 20'''), 42)
        with self.assertRaises(nj.StratErr):
            nj.run("{$x: <$x> <$x> $x}", check_only=True)

    def test_curried_application_and_church_exponentiation(self):
        self.assertEqual(render("<<{$f: {$x: <$f> $x}}> {n: n+1}> 41"), 42)
        self.assertEqual(render("""
            TWO := {$f: {$x: <$f> (<$f> $x)}};
            THREE := {$f: {$x: <$f> (<$f> (<$f> $x))}};
            <<<THREE> TWO> {x: x+1}> 0
        """), 8)

    def test_shadowing_restores_outer_binding(self):
        self.assertEqual(render("<{$x: [<{$x: $x}> 2, $x]}> 1"), [2, 1])
        self.assertEqual(render('<<{x: {"special": x, x: x}}> 3> "special"'), 3)

    def test_plain_variables_can_cross_levels(self):
        self.assertEqual(render("<<{x: {y: x+y}}> 2> 3"), 5)

    def test_clashes_free_names_and_duplicate_binders(self):
        for src in ("{$x: <$x> $x}", "{$x: {$y: $x}}", "{$f: <$f> {x:x}}",
                    "x", "$x", "{[x,[y,x]]: y}", '{"k": x, x: 1}', "{x: [x, $x]}"):
            with self.subTest(src=src), self.assertRaises(nj.StratErr):
                nj.run(src, check_only=True)

    def test_definition_order_and_uniqueness(self):
        for src in ("X := X; X", "X := Y; Y := X; X", "A := 1; A := 2; A",
                    "A := {x: <A> x}; 0", "Missing"):
            for check_only in (True, False):
                with self.subTest(src=src, check_only=check_only), self.assertRaises(nj.StratErr):
                    nj.run(src, check_only=check_only)

    def test_definitions_checked_before_any_evaluation(self):
        with self.assertRaises(nj.StratErr):
            nj.run("A := 1/0; B := B; 1")
        src = "A := 1+2; B := A; <{x:x}> B"
        self.assertIsNone(nj.run(src, check_only=True))
        self.assertEqual(render(src), 3)


class PurityTests(unittest.TestCase):
    def test_one_bit_classification(self):
        for src, expected in (('[1, {"a":true}]', True), ("{x:x}", False),
                              ('{"a":1, k:2}', False), ("[{x:x}]", False),
                              ("<{x:x+1}> 1", True), ("<{$x:$x}> 42", False)):
            with self.subTest(src=src):
                expr = nj.Parser(nj.lex(src)).parse_program().expr
                self.assertIs(nj.check_purity(expr), expected)

    def test_plain_binders_reject_closures(self):
        for src in (
            "<{x:x}> {y:y}", '<{x:x}> {"k":1, k:k}', "<{x:x}> [{y:y}]",
            "<{[x,$f]:x}> [{y:y}, 1]", "<{n:n+1}> (<{$x:$x}> 42)",
            "F:={x:x}; G:=F; <G> {y:y}", "<<Map> {x:x}> [1, {y:y}]",
            '<<Map> {"k":1, k:k}> [{y:y}]',
        ):
            with self.subTest(src=src), self.assertRaises(nj.PurityErr):
                nj.run(src, check_only=True)
        promoted = "<{n: n + 1}> {<{$x: $x}> 42}"
        self.assertIsNone(nj.run(promoted, check_only=True))
        self.assertEqual(render(promoted), 43)

    def test_static_check_visits_every_branch_and_sibling(self):
        for src in ("<If> [true, 42, <{x:x}> {y:y}]", "[{z:z}, <{x:x}> {y:y}]",
                    '{"a":{z:z}, "b":<{x:x}> {y:y}}', '<{"a":1,"b":<{x:x}> {y:y}}> "a"'):
            with self.subTest(src=src), self.assertRaises(nj.PurityErr):
                nj.run(src, check_only=True)

    def test_tuple_slots_are_checked_individually(self):
        self.assertEqual(render("<{[[$f,x],y]:x+y}> [[{n:n},2],3]"), 5)

    def test_runtime_backstop_for_indirect_calls(self):
        # Entering the inner lambda offsets the angle brackets around $f.
        src = "<<{$f: {z: <$f> {y:y}}}> {x:x}> null"
        self.assertIsNone(nj.run(src, check_only=True))
        with self.assertRaisesRegex(nj.EvalErr, "purity violation"):
            nj.run(src)

    def test_shared_definitions_are_checked_without_expansion(self):
        defs = ["F0 := {x:x};"]
        for i in range(1, 41):
            defs.append(f"F{i} := {{x:[<F{i-1}> x, <F{i-1}> x]}};")
        self.assertIsNone(nj.run(" ".join(defs) + " <F40> 1", sandbox=True, check_only=True))


class EvaluationTests(unittest.TestCase):
    def test_lazy_branches(self):
        for src, expected in (("<If> [true, 1, 1/0]", 1), ("false <And> (1/0)", False),
                              ("true <Or> (1/0)", True), ("<Not> false", True),
                              ('<{"k": 1, k: 1/0}> "k"', 1),
                              ("F := {x: 1/0}; 2", 2)):
            with self.subTest(src=src):
                self.assertEqual(render(src), expected)

    def test_computed_builtin_arguments(self):
        self.assertEqual(render("P:=[true,3,4]; <If> P"), 3)
        self.assertTrue(render("P:=[false,true]; <Or> P"))

    def test_map_and_fallbacks(self):
        self.assertEqual(render('<<Map> {"k": 2, x:x}> ["k","v"]'), [2, "v"])
        self.assertEqual(render("<<Map> {n:n*n}> [1,2,3]"), [1, 4, 9])
        self.assertEqual(render("<<Map> {n:1/0}> []"), [])

    def test_merge_is_recursive_and_right_biased(self):
        self.assertEqual(
            render('{"a":{"b":1,"c":2},"d":[1]} <Merge> {"a":{"c":3},"d":[2]}'),
            {"a": {"b": 1, "c": 3}, "d": [2]},
        )

    def test_equality_distinguishes_nested_booleans_from_numbers(self):
        for src in ("true == 1", "[false] == [0]", '{"k":[true]} == {"k":[1]}'):
            with self.subTest(src=src):
                self.assertIs(render(src), False)

    def test_object_equality_ignores_key_order_recursively(self):
        for left, right, equal in (
            ('{"a":1,"b":2}', '{"b":2,"a":1}', True),
            ('[{"x":{"a":1,"b":2}}]', '[{"x":{"b":2,"a":1}}]', True),
            ('{"a":1,"a":2}', '{"a":2}', True),
            ('{"a":[1,2]}', '{"a":[2,1]}', False),
            ('{"a":1,"b":2}', '{"b":2,"a":true}', False),
            ('{"a":1}', '{"b":1}', False),
            ('{"a":1, x:x}', '{"a":1}', False),
        ):
            with self.subTest(left=left, right=right):
                self.assertIs(render(f"{left} == {right}"), equal)
                self.assertIs(render(f"{left} != {right}"), not equal)
        self.assertEqual(nj.fmt(nj.run('{"b":2,"a":1}')), '{"b": 2, "a": 1}')

    def test_stuck_computations_fail_where_evaluated(self):
        for src in (
            "<3> 4", "[<3> 4]", '{"x":<3> 4}', "A := <3> 4; 1", "<{$x:42}> (<3> 4)",
            "<{[x,y]:x}> [1]", '<{"a":1, [x,y]:x}> [1]', '<{"a":1}> 0',
            '<If> [true, 1]', '<And> [true]', '<Merge> []', '1 <LT> "a"',
            '<Map> 3', '<<Map> {x:x}> 3', 'Map + 1', '<Not> (<Map> {x:x})',
        ):
            with self.subTest(src=src):
                self.assertIsNone(nj.run(src, check_only=True))
                with self.assertRaises(nj.EvalErr):
                    nj.run(src)

    def test_functions_and_deferred_expressions_are_valid_results(self):
        self.assertIsInstance(nj.run("{x: <3> x}"), nj.Lam)
        self.assertEqual(nj.fmt(nj.run("Map")), "Map")
        self.assertEqual(nj.fmt(nj.run("<Map> {n:n}")), "<Map> {n: n}")
        self.assertEqual(render("F := <Map> {n:n+1}; <F> [1,2]"), [2, 3])
        self.assertEqual(render('<<Map> {"a":1, x:x}> ["a","b"]'), [1, "b"])
        self.assertEqual(render("<<Map> Not> [true,false]"), [False, True])
        self.assertEqual(render("<<Map> (<Map> {x:x})> [[1]]"), [[1]])
        self.assertEqual(render("<If> [true,42,<3> 4]"), 42)
        self.assertEqual(render('<{"k":7, x:<3> 4}> "k"'), 7)
        self.assertFalse(render("false <And> (<3> 4)"))

    def test_runtime_errors(self):
        for src in ("true + 1", "1 / 0", "1e300 * 1e300", "<If> [1,2,3]",
                    '<{}> "no"', '[] <Merge> {}', '<Not> "no"'):
            with self.subTest(src=src):
                self.assertIsNone(nj.run(src, check_only=True))
                with self.assertRaises(nj.EvalErr):
                    nj.run(src)


class BlockTests(unittest.TestCase):
    def test_result_is_an_expression(self):
        self.assertEqual(render("2 * (x := 3; x = x+4; x)"), 14)
        self.assertEqual(render("(x := 3; x = x+1; y := x; x = 0; [y, x])"), [4, 0])
        self.assertEqual(render("(x := 1; [(x := x+1; x = x+1; x), x])"), [3, 1])
        self.assertEqual(render("<<Map> {n:(x:=n; x=x+1; x*x)}> [1,2]"), [4,9])

    def test_simultaneous_rebinding(self):
        self.assertEqual(render("([a,[b,c]]:=[1,[2,3]]; [c,b,a]=[a,c,b]; [a,b,c])"), [2,3,1])
        self.assertEqual(render("([a,b]:=[0,1];for i in [0,0,0,0,0,0] ([a,b]=[b,a+b]); [a,b])"), [8,13])

    def test_for(self):
        self.assertEqual(render("(s:=10; for x in [2,3] (s = s-x); s)"), 5)
        self.assertEqual(render("(s:=10; for x in [] (s=s/0;); s)"), 10)
        self.assertEqual(render("(s:=1; for x in [2,3] (s=s*x; s=s+1); s)"), 10)
        self.assertEqual(render("(s:=1; for x in [2] (s=s*x); for y in [3] (s=s+y); s)"), 5)
        self.assertEqual(render("(s:=0; for [a,b] in [[1,2],[4,5]] (s=s+a*b); s)"), 22)

    def test_snapshot(self):
        self.assertEqual(render("(xs:=[2,3]; n:=0; for x in xs (xs=[]; n=n+x); [xs,n])"), [[],5])
        self.assertEqual(render('(n:=10; $f:={x:n+x}; n=0; [n, {"then":<$f> 2}])'),
                         [0,{"then":12}])
        self.assertEqual(render("(s:=0; n:=3; for n in [2,5] (m:=1; m=m*n; s=m); [n,s])"), [3,5])

    def test_independent_loop_scopes(self):
        src = """(
          total := 0; biggest := 0;
          for row in [[2, 1], [], [3, 4]] (
            subtotal := 0;
            for x in row (subtotal = subtotal + x; total = total + x);
            biggest = <If> [subtotal <GT> biggest, subtotal, biggest]
          );
          {"total":total, "biggest":biggest}
        )"""
        self.assertEqual(render(src), {"total":10,"biggest":7})
        self.assertEqual(render("(n:=1; for row in [[1,2],[],[3]] (for x in row (n=n+x)); n)"),7)

    def test_conditional_steps_and_lazy_branches(self):
        # Single-variable if without else, with else, and else-if chain.
        self.assertEqual(render("(x := 5; if true (x = x + 10); x)"), 15)
        self.assertEqual(render("(x := 5; if false (x = 1 / 0); x)"), 5)
        self.assertEqual(render("(x := 5; if false (x = 1 / 0) else (x = x * 2;); x)"), 10)
        classify = """
        {n: (
          tag := "zero";
          mag := 0;
          if n <GT> 0 (
            tag = "pos";
            mag = n
          ) else if n <LT> 0 (
            tag = "neg";
            mag = -n
          ) else (
            mag = 0
          );
          [tag, mag]
        )}
        """
        self.assertEqual(render(f"<<Map> {classify}> [-4, 0, 7]"),
                         [["neg", 4], ["zero", 0], ["pos", 7]])

        # Disjoint writes across branches preserve untouched locals in first-write order.
        self.assertEqual(
            render("(a := 1; b := 2; c := 3; if true (t := 10; a = a + t) else (b = 20; c = 30); [a, b, c])"),
            [11, 2, 3],
        )
        self.assertEqual(
            render("(a := 1; b := 2; c := 3; if false (a = 10) else (t := 5; b = b * t; c = 30); [a, b, c])"),
            [1, 10, 30],
        )

        # Conditional updates inside `for` loops and `for` loops inside `if` branches.
        loop_if = """(
          pos := 0; neg := 0; biggest := 0;
          for x in [4, -2, 9, 0, -5, 3] (
            if x <GT> 0 (
              pos = pos + x;
              if x <GT> biggest (biggest = x)
            ) else if x <LT> 0 (
              neg = neg - x
            )
          );
          {"pos": pos, "neg": neg, "biggest": biggest}
        )"""
        self.assertEqual(render(loop_if, sandbox=True), {"pos": 16, "neg": 7, "biggest": 9})
        self.assertEqual(
            render("(s := 0; if true (for x in [2, 3, 4] (s = s + x)); s)"),
            9,
        )

        # Higher-order local updates at their binding stratification level.
        self.assertEqual(
            render("($f := {n: n + 1}; if true ($f = {n: n * 3}); {<$f> 7})"),
            21,
        )

        # Contextual compatibility when locals are named `if` or `else`.
        self.assertEqual(
            render("(if := 10; else := 2; if = if + else; if)"),
            12,
        )

    def test_invalid_conditional_steps(self):
        for src in (
            "(x := 0; if true (); x)",
            "(x := 0; if true (z := 1); x)",
            "(if true (x = 1); x)",
            "(x := 0; y := 0; if true (x := 99; y = x) else (x = 2); [x, y])",
            "(x := 0; y := 0; if true (x = 2) else (x := 99; y = x); [x, y])",
            "(s := 0; for x in [1, 2] (if true (x = 0; s = s + 1)); s)",
            "(x := 0; if 123 (x = 1); x)",
        ):
            with self.subTest(src=src):
                if "123" in src:
                    self.assertIsNone(nj.run(src, check_only=True))
                    with self.assertRaises(nj.EvalErr):
                        nj.run(src)
                else:
                    with self.assertRaises(nj.NewfoundJSONErr):
                        nj.run(src, check_only=True)

    def test_lexical_compatibility(self):
        self.assertEqual(render("for := 1; in := 2; (for+in)"), 3)
        self.assertEqual(render("(for:=0; for x in [3] (for = for+x); for)"), 3)
        self.assertEqual(render("Fold:={x:x}; (s:=0;for x in [1,2] (s=s+x); <Fold> s)"), 3)
        self.assertEqual(render("(([1,2]))"), [1,2])
        self.assertEqual(render("([true, false, [1]])"), [True,False,[1]])
        self.assertEqual(render("a:=2; ([[a],a])"), [[2],2])
        self.assertEqual(render("(x:=3; y:=2; x+y)"), 5)
        self.assertEqual(render('("for x in xs (v = x)")'),"for x in xs (v = x)")

    def test_checks_are_unchanged(self):
        self.assertEqual(render('($f:={n:n}; for i in [1,2] ($f={n: <$f> n+1}); {"v":<$f> 10})'),
                         {"v":12})
        with self.assertRaises(nj.StratErr):
            nj.run("($f:={x:x}; $f={x:<$f> x}; <$f> 2)",check_only=True)
        with self.assertRaises(nj.PurityErr):
            nj.run("(x:=0; x={n:n}; x)",check_only=True)
        with self.assertRaises(nj.StratErr):
            nj.run("(s:=0; for x in [] (s=oops); s)",check_only=True)
        with self.assertRaises(nj.StratErr):
            nj.run("(s:=0; for x in [1] (z:=x; s=z); z)",check_only=True)
        self.assertEqual(render("<If> [true,4,(n:=1; n=n/0; n)]"),4)

    def test_invalid_blocks(self):
        for src in ["(x=1;x)", "x:=2; (x=3;x)", "(x:=0;x:=2;x)", "(x:=0;)",
                    "(x:=1; x=2)", "(x:=0; y=1; y:=2; x)", "(x:=2; for x in [3] (x=0); x)",
                    "(x:=2; for y in [3] (y:=2; x=y); x)", "(x:=0; for y in [2] (z:=0; z=1); x)",
                    "(x:=1; for i in [1] (x=x+1; x); x)", "(s:=0; for x in [] (s=1; y=x); s)",
                    "(x:=2; for y in [3] (); x)", "(x:=1; [x,x]=[1,2]; x)", "(x:=0; x=x+1 x)"]:
            with self.subTest(src=src), self.assertRaises(nj.NewfoundJSONErr):
                nj.run(src, check_only=True)

    def test_sandbox(self):
        self.assertEqual(render("(s:=0; for x in [1,2] (s=s+x); s)",sandbox=True),3)
        with self.assertRaises(nj.SandboxErr):
            nj.run("($f:={x:x}; $f)",sandbox=True)
        with self.assertRaises(nj.BudgetErr):
            nj.run("(x:=0; for y in [1,2] (x=[x,x]); x)",budget=nj.Budget(max_alloc_nodes=2))


class FoldTests(unittest.TestCase):
    def test_first_class_and_left_order(self):
        self.assertEqual(render("F:=Fold; SUB:=<F> {[a,x]:a-x}; 100 <SUB> [5,10]"), 85)
        self.assertEqual(render("WITH:={$step:<Fold> $step}; <<WITH> {[a,x]:a+x}> [5,[]]"), 5)
        self.assertEqual(render("Fold:={x:x}; <Fold> 9"), 9)
        self.assertEqual(render("<<Fold> Merge> [{},[{\"a\":1},{\"b\":2}]]"), {"a": 1, "b": 2})

    def test_map_nesting_and_capture(self):
        source = (ROOT / "examples/subtotals.nfj").read_text()
        self.assertEqual(render(source), {"subtotals": [200, 0, 60], "total": 260})
        self.assertEqual(render("<<Fold> {[a,xs]: <<Fold> {[b,x]: b+x}> [a,xs]}> "
                                "[1, [[2,3],[],[4]]]"), 10)
        self.assertEqual(render("k:=2; <<Fold> {[a,x]:a+k*x}> [1,[2,3]]"), 11)
        self.assertEqual(render("<<Fold> {[a,x]:a+x}> [0,<<Map> {x:x*x}> [2,3]]"), 13)
        self.assertEqual(render("<If> [true, 9, <<Fold> {[a,x]:a/x}> [1,[0]]]"), 9)

    def test_higher_order_and_level_clash(self):
        self.assertEqual(render("<<<Fold> {[$a,$x]:$x}> [{z:z},[{v:v*2},{v:v+3}]]> 10"), 13)
        with self.assertRaises(nj.StratErr):
            nj.run("<<Fold> {[$a,x]:<$a> x}> [0,[1]]", check_only=True)

    def test_bad_operands(self):
        for src in ["<Fold> 42", "<<Fold> {[a,x]:a+x}> [0,3]",
                    "<<Fold> {[a,x]:a+x}> [0,[],3]", "<<Fold> {[a,x]:a/x}> [1,[0]]"]:
            with self.subTest(src=src), self.assertRaises(nj.EvalErr):
                nj.run(src)

    def test_sandbox(self):
        self.assertEqual(render("<<Fold> {[a,x]:a+x}> [0,[2,3]]", sandbox=True), 5)
        with self.assertRaises(nj.BudgetErr):
            nj.run("<<Fold> {[a,x]:[a,a]}> [0,[1,2,3,4,5]]", sandbox=True,
                   budget=nj.Budget(max_output_nodes=30))
        with self.assertRaises(nj.BudgetErr):
            nj.run("<<Fold> {[a,x]:a+x}> [0,[1,2,3,4]]", sandbox=True,
                   budget=nj.Budget(max_steps=18))


class SandboxTests(unittest.TestCase):
    def test_higher_order_variables_only_forbidden_as_tokens(self):
        with self.assertRaises(nj.SandboxErr):
            nj.run("{$f: {$x: <$f> $x}}", sandbox=True, check_only=True)
        self.assertEqual(render('"$x" -- $f', sandbox=True), "$x")

    def test_input_byte_limit_runs_before_lexing(self):
        exact = '"' + "a" * 65_534 + '"'
        self.assertEqual(len(exact.encode("utf-8")), 65_536)
        self.assertEqual(render(exact, sandbox=True), "a" * 65_534)

        oversized = '"' + "a" * 65_535 + '"'
        with mock.patch.object(nj, "lex", side_effect=AssertionError("lex must not run")):
            with self.assertRaisesRegex(nj.SandboxErr, "input size limit exceeded"):
                nj.run(oversized, sandbox=True)

        # Multi-byte UTF-8 payloads are measured in encoded UTF-8 bytes, not code points.
        self.assertEqual(render('"😀"', sandbox=True, budget=nj.Budget(max_input_bytes=6)), "😀")
        with mock.patch.object(nj, "lex", side_effect=AssertionError("lex must not run")):
            with self.assertRaisesRegex(nj.SandboxErr, "6 bytes"):
                nj.run('"😀a"', sandbox=True, budget=nj.Budget(max_input_bytes=6), check_only=True)

    def test_token_and_nesting_limits(self):
        for src, limits in (("[1,2]", {"max_tokens": 4}), ("[[0]]", {"max_nesting": 1})):
            with self.subTest(src=src), self.assertRaises(nj.SandboxErr):
                nj.run(src, sandbox=True, budget=nj.Budget(**limits), check_only=True)
        self.assertEqual(render("[1,2]", sandbox=True, budget=nj.Budget(max_tokens=5)), [1, 2])

    def test_evaluator_limits(self):
        cases = (
            ("<<Map> {x:x+1}> [1,2,3,4]", {"max_steps": 12}, "step budget"),
            ("<<Map> {x:x+1}> [1,2,3]", {"max_alloc_nodes": 4}, "allocation budget"),
            ("1 + 2 * 3", {"max_eval_depth": 1}, "recursion depth"),
            ("D:={x:[x,x]}; " + "<D> " * 8 + "0", {"max_output_nodes": 32}, "output size"),
            ("S:={x:x*x}; " + "<S> " * 8 + "2", {"max_int_bits": 128}, "bit-width"),
        )
        for src, limits, message in cases:
            with self.subTest(limits=limits), self.assertRaisesRegex(nj.BudgetErr, message):
                nj.run(src, sandbox=True, budget=nj.Budget(**limits))

    def test_integer_limit_includes_literals_and_dead_branches(self):
        for src in ("256", "-256", "<If> [true, 0, 256]", "9" * 5000):
            with self.subTest(src=src[:30]), self.assertRaisesRegex(nj.BudgetErr, "bit-width"):
                nj.run(src, sandbox=True, budget=nj.Budget(max_int_bits=8), check_only=True)
        self.assertEqual(render("-255", sandbox=True, budget=nj.Budget(max_int_bits=8)), -255)

    def test_flat_expressions_fail_cleanly(self):
        with self.assertRaises(nj.BudgetErr):
            nj.run("1+" * 700 + "1", sandbox=True)


class IntegrationTests(unittest.TestCase):
    def cli(self, *args, stdin="", status=0):
        result = subprocess.run(
            [sys.executable, str(ROOT / "NewfoundJSON.py"), *args],
            input=stdin, text=True, capture_output=True, timeout=10, cwd=ROOT,
        )
        self.assertEqual(result.returncode, status, result.stderr)
        self.assertNotIn("Traceback", result.stderr)
        return result

    def test_manager_examples(self):
        twice = "TWICE := {$f: {$x: <$f> <$f> $x}};"
        chain = '"Ada":"Grace", "Grace":"Edsger", "Edsger":"Alan", "Alan":"Emmy"'
        plain = twice + "MANAGER := {" + chain + "};"
        fallback = twice + "MANAGER := {" + chain + ", x:x};"
        four = "<<<TWICE> TWICE> MANAGER>"
        sixteen = "<<<<TWICE> TWICE> TWICE> MANAGER>"
        self.assertEqual(render(plain + '<MANAGER> <MANAGER> "Ada"'), "Edsger")
        self.assertEqual(render(plain + '<<TWICE> MANAGER> "Ada"'), "Edsger")
        self.assertEqual(render(plain + four + ' "Ada"'), "Emmy")
        with self.assertRaisesRegex(nj.EvalErr, "missing JSON key 'Emmy'"):
            nj.run(plain + four + ' "Grace"')
        self.assertEqual(render(fallback + four + ' "Grace"'), "Emmy")
        self.assertEqual(render(fallback + sixteen + ' "Ada"'), "Emmy")
        # A fixed point alone cannot distinguish four lookups from sixteen.
        counter = json.dumps({str(i): str(i + 1) for i in range(16)})
        self.assertEqual(render(twice + f'MANAGER := {counter};' + sixteen + ' "0"'), "16")
        self.assertEqual(render(twice + "<<<TWICE> TWICE> {n:n+1}> 0"), 4)
        with self.assertRaisesRegex(nj.StratErr, "stratification clash"):
            nj.run("{$t: <<$t> $t> {n:n+1}}", check_only=True)

    def test_readme_application_examples(self):
        doc = (ROOT / "README.md").read_text(encoding="utf-8")
        heading = "## What happens if you apply `TWICE` to `Map`?"
        compass = doc.split(heading, 1)[1].split("\n## ", 1)[0]
        grid, turns = [block.split("```", 1)[0] for block in compass.split("```text\n")[1:]]
        expected = json.loads(compass.split("```json\n", 1)[1].split("```", 1)[0])
        self.assertEqual(expected, [["S", "S", "W"], ["E", "N", "W"]])
        self.assertEqual(render(grid), expected)
        self.assertEqual(render(turns), "N")

    def test_cli_stuck_terms_and_valid_functions(self):
        for args in (("-e", "<3> 4"), ("--sandbox", "--pretty", "-e", "[<3> 4]")):
            result = self.cli(*args, status=1)
            self.assertIn("EvalErr", result.stderr)
            self.assertEqual(result.stdout, "")
        self.assertEqual(self.cli("-e", "<Map> {x:x}").stdout, "<Map> {x: x}\n")
        self.assertEqual(self.cli("-e", '{"a":1,"b":2} == {"b":2,"a":1}').stdout, "true\n")

    def test_documented_failover(self):
        example = (ROOT / "examples/failover.nfj").read_text(encoding="utf-8")
        self.assertIn(example, (ROOT / "README.md").read_text(encoding="utf-8"))
        output = self.cli("--pretty", "examples/failover.nfj").stdout
        london = "https://lon.example.com"
        frankfurt = "https://fra.example.com"
        dublin = "https://dub.example.com"
        self.assertEqual(json.loads(output), {
            "normal": {
                "/orders": london, "/returns": london,
                "/search": frankfurt, "/images": dublin,
            },
            "londonDown": {
                "/orders": frankfurt, "/returns": frankfurt,
                "/search": frankfurt, "/images": dublin,
            },
            "bothDown": {
                "/orders": dublin, "/returns": dublin,
                "/search": dublin, "/images": dublin,
            },
        })

    def test_sandbox_overlay(self):
        output = self.cli("--sandbox", "--pretty", "examples/overlay.nfj").stdout
        self.assertIn("\n  {", output)
        gateway, worker = json.loads(output)
        self.assertEqual([gateway["name"], worker["name"]], ["gateway", "canary-worker"])
        for service in (gateway, worker):
            self.assertEqual(service["net"], {"host": "0.0.0.0", "port": 443, "tls": True})
            self.assertEqual(service["replicas"], 6)
            self.assertIs(service["secure"], True)
        self.assertEqual(gateway["features"], {"canary": False, "rate_limit": 5000})
        self.assertEqual(worker["features"], {"canary": True, "rate_limit": 250})

    def test_interpreter_entry_points(self):
        self.assertIn("NewfoundJSON", self.cli("--help").stdout)
        self.assertEqual(self.cli("-e", "1+2").stdout, "3\n")
        self.assertEqual(self.cli(stdin="2*4").stdout, "8\n")
        self.assertEqual(self.cli("--check-only", "-e", "1/0").stdout, "OK\n")
        self.assertIn("All self-tests passed", self.cli("--self-test").stdout)

    def test_cli_errors(self):
        for args, message in (
            (("--sandbox", "--max-output", "2", "-e", "[1,2]"), "BudgetErr"),
            (("--sandbox", "--max-steps", "1", "-e", "1+2"), "BudgetErr"),
            (("--sandbox", "-e", "{$x:$x}"), "SandboxErr"),
            (("-e", r'"\q"'), "SyntaxErr"),
            (("-e", "1/0"), "EvalErr"),
            (("missing-input.nfj",), "FileNotFoundError"),
        ):
            with self.subTest(args=args):
                result = self.cli(*args, status=1)
                self.assertEqual(result.stdout, "")
                self.assertIn(message, result.stderr)


    def test_braced_stratified_formatter_and_cli(self):
        messy = (
            'S := { -- D0\n'
            '  $x: { -- D1\n'
            '      $y: {\n'
            '  $z:\n'
            '    < <$x> {$z} > ( -- 0-shift\n'
            '      $raw := <$y> $z;\n'
            '      if ($raw == null) ($raw = 0);\n'
            '      $raw\n'
            '    )\n'
            ' }\n'
            '}\n'
            '};\n'
            '{"esc": "\\u2603\\n--", "neg": - -1, "s": [<<<S> {a: {b: a + b}}> {c: c}> 5, <<<S> {a: {b: a + b}}> {c: null}> 5]}'
        )
        formatted = nj.format_nfj(messy)
        self.assertEqual(nj.format_nfj(formatted), formatted)
        self.assertIn("S := { -- D0\n    $x: { -- D1\n        $y: {\n            $z:\n", formatted)
        self.assertIn(
            "            <<$x> {$z}> ( -- 0-shift\n"
            "            $raw := <$y> $z;\n"
            "            if ($raw == null) ($raw = 0);\n"
            "            $raw\n"
            "            )\n",
            formatted,
        )
        self.assertIn('"\\u2603\\n--"', formatted)
        self.assertIn("- -1", formatted)
        self.assertEqual(
            [(t.kind, t.text) for t in nj.lex(messy)],
            [(t.kind, t.text) for t in nj.lex(formatted)],
        )
        self.assertEqual(render(formatted), {"esc": "☃\n--", "neg": 1, "s": [10, 5]})
        self.assertEqual(self.cli("--fmt", stdin=messy).stdout, formatted)
        self.assertIn("SyntaxErr", self.cli("--fmt", "--pretty", "-e", "1", status=1).stderr)

        corpus = json.loads((ROOT / "native" / "programs.json").read_text(encoding="utf-8"))
        corpus.extend(p.read_text(encoding="utf-8") for p in sorted((ROOT / "examples").glob("*.nfj")))
        for src in corpus:
            with self.subTest(src=src):
                out = nj.format_nfj(src)
                self.assertEqual(nj.format_nfj(out), out)
                self.assertEqual(
                    [(t.kind, t.text) for t in nj.lex(src)],
                    [(t.kind, t.text) for t in nj.lex(out)],
                )


    def test_expression_if_and_explicit_lookup(self):
        # Expression-position `if ... else ...` with `else if` chaining and lazy branches.
        self.assertEqual(render("if true (10) else (1 / 0)"), 10)
        self.assertEqual(render("if false (1 / 0) else (20)"), 20)
        self.assertEqual(
            render(
                '<<Map> {n: if n <GT> 0 ("pos") else if n <LT> 0 ("neg") else ("zero")}> [-3, 0, 5]',
                sandbox=True,
            ),
            ["neg", "zero", "pos"],
        )
        # Arithmetic, local-block branches, and block-step vs expression-if disambiguation.
        self.assertEqual(render("100 + if 2 <LT> 3 (t := 4; t * 5) else (0) * 2"), 140)
        self.assertEqual(
            render("(acc := 10; if true (acc = acc + 5); if acc == 15 (acc * 2) else (0))"),
            30,
        )
        self.assertEqual(
            render("if if false (false) else (true) (42) else (0)"),
            42,
        )
        # Contextual compatibility for variables named `if` and `else`.
        self.assertEqual(render("if := 10; else := 3; [if, else, if - (else), if <GT> else]"), [10, 3, 7, True])
        self.assertEqual(render('if := {"else": 99}; <if> "else"'), 99)

        # Lookups are applications, including nested keys and computed objects.
        overlay = """
        BASE_SVC := {
            "replicas": 1,
            "net": {"host": "0.0.0.0", "port": 8080, "tls": false},
            "features": {"canary": false, "true": "kw", "Map": "upper", "null": "nil"}
        };
        OVERRIDE := {"net": {"port": 443, "tls": true}};
        m := BASE_SVC <Merge> OVERRIDE;
        {
            "secure": <<m> "net"> "tls" <And> (<<m> "net"> "port" == 443 <Or> <<m> "net"> "port" == 8443),
            "rate": if <Not> <<m> "features"> "canary" (5000) else (250),
            "neg_port": -<<m> "net"> "port",
            "inline": <<(BASE_SVC <Merge> OVERRIDE)> "net"> "host",
            "choice": <if true ({"port": 80}) else ({"port": 81})> "port",
            "special_keys": [<<m> "features"> "true", <<m> "features"> "Map", <<m> "features"> "null"],
            "float_safe": 1.5 + 0.25
        }
        """
        self.assertEqual(
            render(overlay, sandbox=True),
            {
                "secure": True,
                "rate": 5000,
                "neg_port": -443,
                "inline": "0.0.0.0",
                "choice": 80,
                "special_keys": ["kw", "upper", "nil"],
                "float_safe": 1.75,
            },
        )
        # Stratification behavior of `<e> "field"`:
        # Works at any depth for `low` variables, `UPPER` globals, and pure JSON objects,
        # while `$high` visits `e` at `depth - 1` (just like `<$m> "k"`).
        self.assertEqual(
            render('G := {"k": 7}; <<{x: {y: [<G> "k", <x> "k", <y> "k"]}}> {"k": 8}> {"k": 9}'),
            [7, 8, 9],
        )
        self.assertEqual(render('<{$m: {"v": <$m> "k"}}> {"k": 42}'), {"v": 42})
        with self.assertRaises(nj.StratErr):
            nj.run('{$m: <$m> "k"}', check_only=True)

        # Malformed conditionals and implicit field access are syntax errors.
        for bad in (
            "if true (1)",
            "if true 1 else (2)",
            "if true (1) else 2",
            "(x := 0; if true (x = 1))",
            "(x := 0; if true (x = 1) else (x = 2))",
            'm := {"port": 443}; m.port',
            'G := {"k": 1}; G.k',
            '{$x: $x.a}',
            '{$x: ($x).a}',
            'if true (42) else (1 .bad)',
            '{"a": 1}.a',
            "m.",
            "m.1",
            "m.$x",
            ".field",
            "1.a",
            "1.",
        ):
            with self.subTest(bad=bad), self.assertRaises(nj.SyntaxErr):
                nj.run(bad, check_only=True)

        # Formatting preserves the explicit lookups.
        fmt_out = nj.format_nfj(overlay)
        self.assertEqual(nj.format_nfj(fmt_out), fmt_out)
        self.assertIn('<<m> "net"> "port" == 443', fmt_out)


if __name__ == "__main__":
    unittest.main()
