"""Regression tests for the verified layout reader. Run after ./native/build.sh."""
import json
from pathlib import Path
import re
import shutil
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
        self.value("F := {x:x+1}\nG := {x:x*2}\nF G\n\t10", 21)
        self.value("F := {x:x+1}\nG := {x:x*2}\nF\nG\n\t10", 21)
        self.value("F := {x:{y:x-y}}\nF\n\t10\n\t\t3", 7)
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
        src = "UNUSED:={$t1_x:$t1_x}; <{$x:{$x:$x}}> 42"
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

    def test_printing_skips_purity_and_evaluation(self):
        for src in ("1/0", "<{x:x}> {n:n}"):
            self.assertEqual(cli("--tabs", src=to_tabs(src), ok=False), cli(src=src, ok=False))
        for src in ("{$x:<$x> $x}", "BAD := MISSING; 3", "1 +"):
            self.assertTrue(cli("--to-tabs", src=src, ok=False))

    def test_computed_heads_and_shadowing(self):
        # Both high locals are spelled $x. They occupy distinct namespaces.
        self.value("APPLY :=\n\tλ$x\n\t\tλ$x\n\t$x\n\t\t$x\n"
                   "APPLY\n\t{n:n+1}\n\t\t41", 42)
        self.value("TWICE :=\n\tλ$f\n\t\tλ$x\n\t$f $f\n\t\t$x\n"
                   "TWICE\n\tTWICE\n\t\t{n:n+1}\n\t\t\t0", 4)
        self.value("λ$x\n$x\n\tλ$y\n\t$y\n\t9", 9)

    def test_inline_and_multiline_groups(self):
        self.value('INC := {x:x+1}\n{\n  "x": INC\n\t  4,\n\t  "ys": [1,2]\n}',
                   {"x": 5, "ys": [1, 2]})
        self.value('F := {"x": 3, k: k}\nF\n\t"y"', "y")
        self.value("AT1 :=\n\tλ$f {\n\t  $f\n\t\t  1\n\t}\nAT1\n\t{n:n+1}", 2)
        self.value("x := 2; y := 4; x*y", 8)
        self.value("x := 2\ny := 4\nx*y", 8)
        self.value('λx\n\tλy\n\tx\n1\n\t2', 1)

    def test_bulk_operations(self):
        self.value('Keys\n\t{"b":1,"a":2,"b":3,k:1/0}', ["b", "a"])
        self.value('Join\n\t["+",["abc","def"]]', "abc+def")
        self.value("Fold\n\t\tλ[a,x]\n\t\ta+x\n\t\t[0,[1,2,3]]", 6)
        self.value("Map\n\t{n:n*n}\n\t\t[3,4]", [9,16])
        self.value("Filter\n\t{n:n <GT> 0}\n\t\t[-1,0,3]", [3])
        self.value("(\n  n:=0;\n  for xs in [[1],[2,3]] (\n"
                   "    for x in xs (\n      n=n+x\n    )\n  );\n  n\n)", 6)
        self.value("(\n  n := 0\n  for xs in [[1],[2,3]] (\n"
                   "    for x in xs (\n      n = n+x\n    )\n  )\n  n\n)", 6)
        self.value(
            "(\n"
            "  pos := 0;\n"
            "  neg := 0;\n"
            "  for x in [3, -2, 0, 5] (\n"
            "    if x <GT> 0 (\n"
            "      pos = pos + x\n"
            "    ) else if x <LT> 0 (\n"
            "      neg = neg - x\n"
            "    )\n"
            "  );\n"
            "  [pos, neg]\n"
            ")",
            [8, 2],
        )
        self.value("Fold\n\t{[$f,$x]:$x}\n\t\t[{x:x},[{x:x+1}]]\n\t\t\t41", 42)

    def test_flatten_at_definition_and_result(self):
        self.value("A := Flatten\n\t[[[1]], [], [[2,3]]]\nFlatten\n\tA", [1, 2, 3])
        for src in ("([1,2] <Flatten> [3])", "Flatten := <Flatten> [[1], [2,3]]; Flatten"):
            with self.subTest(src=src):
                formatted = cli("--fmt", src=src)
                self.value(to_tabs(formatted), [1, 2, 3])
        # An open plan can be formatted and exported without binding INPUT.
        self.assertIn("INPUT", cli("--fmt", src="<Flatten> INPUT"))
        self.assertIn("INPUT", cli("--to-nfj", src="Flatten\n\tINPUT"))

    def test_flatten_placement_before_export_or_evaluation(self):
        for src in ("UNUSED := {[a,i]: <Flatten> [a,a]}; 3", "A := 1/0; [<Flatten> []]"):
            for flags in (("--fmt",), ("--to-tabs",), ("--to-nfj",),
                          ("--tabs", "--check-only"), ("--tabs",)):
                with self.subTest(src=src, flags=flags):
                    self.assertIn("Flatten", cli(*flags, src=src, ok=False))

    def test_spaces_comments_and_escapes(self):
        s = (EXAMPLES / "fibonacci.nfjt").read_text()
        self.value(s.replace("  ", "       ").replace("\n", "\r\n"), 21)
        self.value('  -- λ and } are comments\rF := {x:x}\rF -- hello\tλ\r'
                   '\t   "λ\\n\\t\\\"--(\\u2603"', 'λ\n\t"--(☃')
        self.value('["\\u0000","λ","😀",1.25e+2]', ["\x00", "λ", "😀", 125])

    def test_bad_layout(self):
        for src in ["F\n \t1", "F\t1", "F\n\t\t1", "F\n    1", "λx", "λ42\n42",
                    "ID := {x:x}\nID\n    3", "λ$x\n$x\n\t$x", "λ$x\nλ$x",
                    "X:=Y\nY:=2\nX", "X:=1\nX:=2\nX", "F := {n:n}", "[1,2}",
                    "{\n  \"k\": 1\n}", "(\n  x:=0;\n\t  x=1;\n  x\n)",
                    "(\n  x:=0;\n  for y in [1] (\n\t    x=y\n  );\n  x\n)"]:
            with self.subTest(src=src):
                self.assertTrue(cli("--tabs", "--check-only", src=src, ok=False))

    def test_low_runtime_check(self):
        # Scope and static purity both succeed; the runtime data pattern must fail.
        src = "D :=\n\tλx\nx\n\tx\n\nF := <<Fold> {[$a,$x]:$x}> [0,[D]]\nF\n\tD"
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

    def test_paste_tabs_corpus_is_trim_safe(self):
        def unqualify(rendered):
            return re.sub(r"\$[tm]\d+_", "$", rendered)

        programs = json.loads((ROOT / "native" / "programs.json").read_text())
        programs.extend(p.read_text() for p in EXAMPLES.glob("*.nfj"))
        for src in programs:
            with self.subTest(src=src):
                pasted = nfj.paste_tabs(src, col=0)
                trimmed = "\n".join(line.rstrip(" \t") for line in pasted.split("\n"))
                self.assertEqual(pasted, trimmed)
                expected = cli(src=src)
                self.assertEqual(unqualify(cli("--tabs", src=trimmed)), expected)
                # Also verify shifting to column 2 keeps every program valid.
                shifted = nfj.paste_tabs(src, col=2)
                self.assertEqual(
                    shifted,
                    "\n".join(line.rstrip(" \t") for line in shifted.split("\n")),
                )
                self.assertEqual(unqualify(cli("--tabs", src=shifted)), expected)

    def test_paste_and_reindent_cross_column_snippets(self):
        # 1. Paste a handwritten .nfjt lambda (rootCol = 0, minTabs = 1) into an object at col 1.
        fib_lines = (EXAMPLES / "fibonacci.nfjt").read_text().splitlines()
        fib_lambda = "\n".join(fib_lines[1:8])
        aligned_lam = nfj.paste_tabs(fib_lambda, col=1)
        self.assertTrue(aligned_lam.startswith("\t\tλticks ("))
        self.assertIn("\n\t\t    [a, b] = [b, a + b]\n", aligned_lam)
        wrapped = "BOX := {\n\t  \"fib\":\n" + aligned_lam + "\n}\n<BOX> \"fib\"\n\t[0,0,0,0,0,0,0,0]"
        self.value(wrapped, 21)

        # 2. Paste an ordinary .nfj multi-line block/object (with optional ';') into a .nfjt object at col 1.
        nfj_snippet = (
            "{\n"
            "  \"sum\": (\n"
            "    total := 0\n"
            "    for x in [10, 20, 12] (\n"
            "      total = total + x\n"
            "    )\n"
            "    total\n"
            "  )\n"
            "}"
        )
        pasted_obj = nfj.paste_tabs(nfj_snippet, col=1)
        self.assertIn("\t\t  \"sum\": (", pasted_obj)
        self.assertIn("\t\t      total = total + x", pasted_obj)
        host = "OUTER := {\n\t  \"nested\": " + pasted_obj.lstrip("\t") + "\n}\nOUTER"
        self.value(host, {"nested": {"sum": 42}})

        # 3. Shift a multi-line juxtaposed field from col 2 down to col 1 preserving spaces.
        field_col2 = "\t  \"/orders\":  $resolve\n\t\t  \"lon\""
        field_col1 = nfj.paste_tabs(field_col2, col=1)
        self.assertEqual(field_col1, "  \"/orders\":  $resolve\n\t  \"lon\"")

        # 4. Convert `--to-tabs` aligned output into free-layout `.nfjt` embeddable inside free layout.
        aligned_infix = to_tabs("2 <{[a,b]:a+b}> 3")
        pasted_infix = nfj.paste_tabs(aligned_infix, col=1)
        self.value("{\n\t  \"five\": " + pasted_infix.lstrip("\t") + "\n}", {"five": 5})

        # 5. Tab-indented JSON array converts cleanly instead of failing array column check.
        tab_json = "[\n\t1,\n\t2\n]"
        self.value("{\n\t  \"arr\": " + nfj.paste_tabs(tab_json, col=1).lstrip("\t") + "\n}",
                   {"arr": [1, 2]})

        # 6. Physical --reindent-tabs shifts min leading tabs directly and preserves post-tab spaces.
        reindented = nfj.reindent_tabs(fib_lambda, col=3)
        self.assertTrue(reindented.startswith("\t\t\tλticks ("))
        self.assertIn("\n\t\t\t    [a, b] = [b, a + b]\n", reindented)
        with self.assertRaises(ValueError):
            nfj.paste_tabs("1", col=-1)
        with self.assertRaises(nfj.NewfoundJSONError):
            nfj.reindent_tabs("F\n \t1", col=1)
        p = subprocess.run([NATIVE, "--paste-tabs", "bad"], input="1", text=True, capture_output=True)
        self.assertEqual(p.returncode, 2)

    def test_braced_formatter_corpus_idempotency_and_parity(self):
        programs = json.loads((ROOT / "native" / "programs.json").read_text(encoding="utf-8"))
        programs.extend(p.read_text(encoding="utf-8") for p in sorted(EXAMPLES.glob("*.nfj")))
        programs.append(
            "-- header comment\n"
            "ARR := [\n"
            "  1, -- first\n"
            "  2,\n"
            "  {\"nested\": [3, 4]}\n"
            "];\n"
            "ARR -- trailing\n"
        )
        for src in programs:
            with self.subTest(src=src):
                formatted = nfj.format_nfj(src)
                self.assertEqual(nfj.format_nfj(formatted), formatted)
                self.assertEqual(formatted, prototype.format_nfj(src))
                self.assertEqual(
                    [(t.kind, t.text) for t in prototype.lex(src)],
                    [(t.kind, t.text) for t in prototype.lex(formatted)],
                )
                self.assertEqual(cli(src=formatted), cli(src=src))
        # Also verify semicolon-free source canonicalizes identically between Lean and Python `--fmt`.
        semi_free = "A := 10 -- note\nB := A + 5\n(\nx := B\nx = x * 2\nx\n)\n"
        self.assertEqual(nfj.format_nfj(semi_free), prototype.format_nfj(semi_free))
        self.assertIn("A := 10; -- note\n", nfj.format_nfj(semi_free))
        self.assertEqual(cli(src=nfj.format_nfj(semi_free)), "30")
        for comment in ("-- header comment", "-- first", "-- trailing"):
            self.assertIn(comment, nfj.format_nfj(programs[-1]))
        with self.assertRaises(nfj.NewfoundJSONError):
            nfj.format_nfj("1 +")
        bad_combo = subprocess.run([NATIVE, "--fmt", "--tabs"], input="1", text=True, capture_output=True)
        self.assertEqual(bad_combo.returncode, 2)

    def test_tabs_lookup_and_expression_if(self):
        src = (
            'CFG := {"net": {"port": 443, "tls": true}}\n'
            "{\n"
            '\t  "port": <<CFG> "net"> "port",\n'
            '\t  "mode": if <<CFG> "net"> "tls" ("https") else ("http")\n'
            "}"
        )
        self.value(src, {"port": 443, "mode": "https"})
        pasted = nfj.paste_tabs('{"p": <<CFG> "net"> "port", "m": if <<CFG> "net"> "tls" (1) else (0)}', col=0)
        self.value("CFG := {\"net\": {\"port\": 80, \"tls\": false}}\n" + pasted, {"p": 80, "m": 0})

    def test_layout_step_boundaries(self):
        self.value("λx (\n  y := if x\n  (1)\n  else\n  (2)\n  y\n)\ntrue", 1)
        self.value("λx (\n  y := 0\n  for n in [1,2]\n  (y = y+n)\n  y\n)\ntrue", 3)
        self.value("λx (\n  y := 0\n  if x (y = 1) else (y = 2)\n  y\n)\ntrue", 1)
        self.value("λx (\n  y := 1\n  <LT> [y,2]\n)\ntrue", True)
        self.value("λx (\n  y := 0\n  if x (y = 3\n + 1) else (y = 2)\n  -y\n)\ntrue", -4)
        for src, result in (("if true (1) else (2) + 3", 4),
                            ('<if true ({"x": 3}) else ({"x": 5})> "x"', 3)):
            self.value(nfj.paste_tabs(src, col=1), result)
        for src in ('CFG := {"k": 1}\nCFG.k', 'λx x.k\n{"k":1}'):
            self.assertTrue(cli("--tabs", src=src, ok=False))


class EditorSupportTests(unittest.TestCase):
    def test_vscode_manifest_and_enter_rules(self):
        ext_dir = ROOT / "editors" / "vscode-nfj"
        pkg = json.loads((ext_dir / "package.json").read_text(encoding="utf-8"))
        langs = {item["id"]: item for item in pkg["contributes"]["languages"]}
        self.assertEqual(langs["nfj"]["extensions"], [".nfj"])
        self.assertEqual(langs["nfjt"]["extensions"], [".nfjt"])

        defaults = pkg["contributes"]["configurationDefaults"]["[nfjt]"]
        self.assertIs(defaults["editor.insertSpaces"], False)
        self.assertEqual(defaults["editor.renderWhitespace"], "boundary")
        self.assertIs(defaults["files.trimTrailingWhitespace"], False)

        nfj_defaults = pkg["contributes"]["configurationDefaults"]["[nfj]"]
        self.assertIs(nfj_defaults["editor.insertSpaces"], True)
        self.assertEqual(nfj_defaults["editor.tabSize"], 4)
        self.assertIs(nfj_defaults["editor.semanticHighlighting.enabled"], True)

        token_types = {t["id"] for t in pkg["contributes"]["semanticTokenTypes"]}
        self.assertTrue({
            "nfjStratum0", "nfjStratum1", "nfjStratum2", "nfjStratum3", "nfjStratum4",
            "nfjStratumNegative", "nfjStratumMismatch", "nfjLowVar", "nfjGlobal", "nfjBuiltin",
        }.issubset(token_types))

        commands = {c["command"] for c in pkg["contributes"]["commands"]}
        self.assertTrue({
            "nfj.checkDocument",
            "nfj.formatDocument",
            "nfj.convertToTabs",
            "nfj.convertToNfj",
            "nfj.inferDepth",
            "nfj.pasteAlignedTabs",
        }.issubset(commands))

        nfj_cfg = json.loads((ext_dir / "language-configuration.nfj.json").read_text(encoding="utf-8"))
        brace_outdent, brace_indent, zero_shift = nfj_cfg["onEnterRules"]
        self.assertIsNotNone(re.compile(brace_outdent["beforeText"]).match("S = {"))
        self.assertIsNotNone(re.compile(brace_outdent["afterText"]).match("    }"))
        self.assertEqual(brace_outdent["action"], {"indent": "indentOutdent"})
        self.assertIsNotNone(re.compile(brace_indent["beforeText"]).match("    $x: {"))
        self.assertEqual(brace_indent["action"], {"indent": "indent"})
        self.assertIsNotNone(re.compile(zero_shift["beforeText"]).match("            <<$x> {$z}> ("))
        self.assertIsNotNone(re.compile(zero_shift["beforeText"]).match("SERVICES = ["))
        self.assertIsNone(re.compile(zero_shift["beforeText"]).match("-- comment ("))
        self.assertEqual(zero_shift["action"], {"indent": "none"})

        nfjt_cfg = json.loads((ext_dir / "language-configuration.nfjt.json").read_text(encoding="utf-8"))
        paren_rule = nfjt_cfg["onEnterRules"][0]
        pattern = re.compile(paren_rule["beforeText"])
        self.assertIsNotNone(pattern.match("\tλticks ("))
        self.assertIsNotNone(pattern.match("\t  for _ in ticks ("))
        self.assertIsNone(pattern.match("\t  \tbad ("))
        self.assertEqual(paren_rule["action"], {"indent": "none", "appendText": "  "})

        for grammar in ("nfj.tmLanguage.json", "nfjt.tmLanguage.json"):
            data = json.loads((ext_dir / "syntaxes" / grammar).read_text(encoding="utf-8"))
            self.assertIn("repository", data)
            self.assertNotIn("property", data["repository"])
            self.assertFalse(any(entry["include"].endswith("#property") for entry in data["patterns"]))
            if grammar == "nfj.tmLanguage.json":
                builtin = re.compile(data["repository"]["builtin"]["match"])
                self.assertIsNotNone(builtin.fullmatch("Keys"))
                self.assertIsNotNone(builtin.fullmatch("Join"))
                self.assertIsNotNone(builtin.fullmatch("Flatten"))
            else:
                self.assertIn({"include": "source.nfj#builtin"}, data["patterns"])

    @unittest.skipUnless(shutil.which("node") and NATIVE.exists(), "requires node and native/nfj")
    def test_vscode_paste_helper_end_to_end(self):
        helper = ROOT / "editors" / "vscode-nfj" / "lib" / "nfjt.js"
        script = f"""
const assert = require("assert");
const {{ execFileSync }} = require("child_process");
const nfjt = require({json.dumps(str(helper))});

// 1. Inside `(` block at 1 tab + 2 spaces: targetCol is 1 and 2-space indent is preserved.
const prefix1 = "FIB :=\\n\\tλticks (\\n\\t  ";
const info1 = nfjt.inferCursorTabColumn(prefix1);
assert.strictEqual(info1.targetCol, 1);
const aligned1 = execFileSync({json.dumps(str(NATIVE))}, ["--paste-tabs", String(info1.targetCol)], {{
  input: "[a, b] := [0, 1];\\na",
  encoding: "utf8",
}});
const edit1 = nfjt.preparePasteEdit(prefix1, aligned1);
const doc1 = prefix1.slice(0, prefix1.length - edit1.replaceLinePrefixChars) + edit1.text + "\\n\\t)\\nFIB\\n\\t[]";
assert.strictEqual(
  execFileSync({json.dumps(str(NATIVE))}, ["--tabs"], {{ input: doc1, encoding: "utf8" }}).trim(),
  "0"
);

// 2. Inline after `"normal": ` inside top-level `{{`: targetCol is 1, no illegal mid-line tab!
const prefix2 = "{{\\n  \\"normal\\": ";
const info2 = nfjt.inferCursorTabColumn(prefix2);
assert.strictEqual(info2.targetCol, 1);
const aligned2 = execFileSync({json.dumps(str(NATIVE))}, ["--paste-tabs", String(info2.targetCol)], {{
  input: "PROXY\\n\\tORIGIN",
  encoding: "utf8",
}});
const edit2 = nfjt.preparePasteEdit(prefix2, aligned2);
const doc2 = "ORIGIN := 42\\nPROXY := {{x: x}}\\n" + prefix2 + edit2.text + "\\n}}";
assert.deepStrictEqual(
  JSON.parse(execFileSync({json.dumps(str(NATIVE))}, ["--tabs"], {{ input: doc2, encoding: "utf8" }})),
  {{ normal: 42 }}
);

// 3. Diagnostic parser extracts 0-based line numbers.
const diag = nfjt.parseDiagnostic("a\\nb\\nc", "NewfoundJSON: line 2: tabs must precede all spaces and code");
assert.strictEqual(diag.line, 1);
"""
        subprocess.run(["node", "-e", script], check=True, timeout=15)

    @unittest.skipUnless(shutil.which("node"), "requires node")
    def test_vscode_nfj_stratum_semantic_tokens_and_decorations(self):
        stratum_js = ROOT / "editors" / "vscode-nfj" / "lib" / "nfj_stratum.js"
        programs_path = ROOT / "native" / "programs.json"
        script = f"""
const assert = require("assert");
const fs = require("fs");
const stratum = require({json.dumps(str(stratum_js))});

// 1. S_clamped: $x at D1, $y at D2, $z & $raw at D3, multi-line `(...)` block detected, zero clashes.
const src = [
  "S_clamped := {{",
  "    $x: {{",
  "        $y: {{",
  "            $z:",
  "            <<$x> {{$z}}> (",
  "            $raw := <$y> $z",
  "            if ($raw == null) ($raw = 0)",
  "            $raw",
  "            )",
  "        }}",
  "    }}",
  "}}",
  "LOW_FN := {{low: <Map> {{k: low + k}}}}",
  "S_clamped",
].join("\\n");
const res = stratum.analyzeNfjStrata(src);
assert.deepStrictEqual(res.diagnostics, []);
assert.strictEqual(res.multilineParenBlocks.length, 1);
assert.deepStrictEqual(res.multilineParenBlocks[0], {{ startLine: 4, endLine: 8, depth: 3 }});

const byLineAndCol = new Map(res.semanticTokens.map((t) => [`${{t.line}}:${{t.character}}`, t]));
assert.strictEqual(byLineAndCol.get("0:0").tokenType, "nfjGlobal");
assert.strictEqual(byLineAndCol.get("1:4").tokenType, "nfjStratum1");
assert.strictEqual(byLineAndCol.get("2:8").tokenType, "nfjStratum2");
assert.strictEqual(byLineAndCol.get("3:12").tokenType, "nfjStratum3");
assert.strictEqual(byLineAndCol.get("4:14").tokenType, "nfjStratum1"); // <<$x> ...>
assert.strictEqual(byLineAndCol.get("4:19").tokenType, "nfjStratum3"); // {{$z}}
assert.strictEqual(byLineAndCol.get("5:12").tokenType, "nfjStratum3"); // $raw :=
assert.strictEqual(byLineAndCol.get("5:21").tokenType, "nfjStratum2"); // <$y>
assert.strictEqual(byLineAndCol.get("5:25").tokenType, "nfjStratum3"); // $z
assert.strictEqual(byLineAndCol.get("6:31").tokenType, "nfjStratum3"); // $raw =
assert.ok((byLineAndCol.get("6:31").modifiers & stratum.MOD_BIT.modification) !== 0);
assert.strictEqual(byLineAndCol.get("12:11").tokenType, "nfjLowVar");
assert.strictEqual(byLineAndCol.get("12:17").tokenType, "nfjBuiltin");

// 2. Stratum mismatches are flagged immediately.
const clash1 = stratum.analyzeNfjStrata("{{$x: <$x> $x}}");
assert.strictEqual(clash1.diagnostics.length, 1);
assert.match(clash1.diagnostics[0].message, /bound at D1, used at D0/);
assert.ok(clash1.semanticTokens.some((t) => t.tokenType === "nfjStratumMismatch"));

const clash2 = stratum.analyzeNfjStrata("{{$x: {{$y: $x}}}}");
assert.strictEqual(clash2.diagnostics.length, 1);
assert.match(clash2.diagnostics[0].message, /bound at D1, used at D2/);

// Check the shared corpus for false positives.
const programs = JSON.parse(fs.readFileSync({json.dumps(str(programs_path))}, "utf8"));
for (const prog of programs) {{
  const r = stratum.analyzeNfjStrata(prog);
  assert.deepStrictEqual(r.diagnostics, [], `Unexpected diagnostic on: ${{prog}} -> ${{JSON.stringify(r.diagnostics)}}`);
}}
"""
        subprocess.run(["node", "-e", script], check=True, timeout=15)

    @unittest.skipUnless(shutil.which("node"), "requires node")
    def test_vscode_signed_depth_and_lexical_scope(self):
        helper = ROOT / "editors" / "vscode-nfj" / "lib" / "nfj_stratum.js"
        script = r"""
const assert = require("node:assert/strict");
const { analyzeNfjStrata: analyze } = require(process.argv[1]);

function clean(src) {
  const { semanticTokens, diagnostics } = analyze(src);
  assert.deepEqual(diagnostics, [], src);
  const positions = semanticTokens.map(t => [t.line, t.character].join(":"));
  assert.equal(new Set(positions).size, positions.length, "duplicate semantic token: " + src);
  return semanticTokens;
}

const negative = clean("<<{$x: $x}> {x: x}> 1");
for (const name of ["Keys", "Join", "Flatten"]) {
  const rhs = name === "Flatten" ? "<Flatten> []" : name;
  const tokens = clean(name + " := " + rhs + "; " + name);
  assert.deepEqual(tokens.map(t => t.tokenType), ["nfjGlobal", "nfjBuiltin", "nfjGlobal"]);
}
assert.deepEqual(negative.slice(0, 2).map(t => t.tokenType), ["nfjStratumNegative", "nfjStratumNegative"]);
assert.match(analyze("<<{$x: <$x> 0}> 1> 2").diagnostics[0].message, /bound at D-1, used at D-2/);

for (const src of [
  "($x := (y := 1; y); $x)",
  "$x := ([$y, $z] := [1, 2]; $y + $z)\n$x",
  "$x := 42; <{a: y := 1; $x}> 0",
  "($x := 1;\n$y := 2;\n$x + $y)",
  "($x := 1; ($x := $x + 1; $x) + $x)",
  "($x := true\n<Not> $x)",
  "($x := 1\n-$x)",
  "($sum := 0; for $i in ([1,2]) ($sum = $sum + $i); $sum)",
  "($sum := 0; for $i in if true ([1]) else ([2]) ($sum = $sum + $i); $sum)",
  "($sum := 0; for $i in [[1]] (for $j in $i ($sum = $sum + $j)); $sum)",
]) clean(src);

// No new binding is visible in its own initializer, including continuations.
for (const rhs of ["$x", "(y := 1; $x)", "1 +\n$x", "<Not>\n$x", "if true\n($x)\nelse (0)",
                   ...["+", "*", "/", "==", "!="].map(op => "1\n" + op + " $x")]) {
  const r = analyze("($x := " + rhs + "; $x)");
  assert.equal(r.diagnostics.length, 1, rhs);
  assert.match(r.diagnostics[0].message, /unbound.*\$x/);
  assert.equal(r.semanticTokens.at(-1).tokenType, "nfjStratum0");
}
const loop = analyze("($s := 0; for $i in ([$i]) ($s = $s + $i); $i)");
assert.equal(loop.diagnostics.length, 2);
assert.ok(loop.diagnostics.every(d => /unbound.*\$i/.test(d.message)));
"""
        subprocess.run(["node", "-e", script, str(helper)], check=True, timeout=15)


if __name__ == "__main__":
    unittest.main()
