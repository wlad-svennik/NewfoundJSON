"""Translate a pre-branch .nfj or .nfjt file to stdout without evaluating it."""

import argparse
from dataclasses import replace
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import NewfoundJSON as nj
import newfoundjson


def swap_assignments(source: str, *, tabs: bool) -> str:
    # Mask layout lambdas only for the token scan. Slice the original text so
    # comments, JSON escapes, indentation, '==' and '!=' survive unchanged.
    tokens = nj.lex(source.replace("λ", " ") if tabs else source)
    pieces = []
    start = 0
    for i, token in enumerate(tokens):
        if token.kind != "=":
            continue
        if i and tokens[i-1].kind == ":":
            colon = tokens[i-1].pos
            pieces.append(source[start:colon])
            start = colon + 1
        else:
            pieces.extend((source[start:token.pos], ":"))
            start = token.pos
    return "".join(pieces) + source[start:]


class LegacyParser(nj.Parser):
    """Parse the renamed operators using the old whitespace and let scopes."""

    def __init__(self, source):
        tokens = nj.lex(source)
        self.breaks = {i for i, t in enumerate(tokens) if t.nl and t.text in ("-", "<")}
        super().__init__([replace(t, nl=False) for t in tokens])
        self.edits = []
        self.group_rhs = False

    def _can_continue_nl(self, mode):
        if mode == "stmt" and self.i in self.breaks:
            self.group_rhs = True
        return True

    def parse_expr(self, mode="free"):
        if mode != "stmt":
            return super().parse_expr(mode)
        start = self.peek().pos
        saved = self.group_rhs
        self.group_rhs = False
        expr = super().parse_expr(mode)
        if self.group_rhs:
            last = self.tokens[self.i - 1]
            self.edits.append((start, 0, "("))
            self.edits.append((last.pos + len(last.text), 0, ")"))
        self.group_rhs = saved
        return expr

    def parse_atom(self):
        if self.peek().text != "let" or not self._binding_start_at(self.i + 1):
            return super().parse_atom()
        keyword = self.eat("LOWER")
        self.edits.append((keyword.pos, 3, "("))
        bindings = []
        while True:
            pat = self.parse_pattern()
            self.eat(":")
            self.eat("=")
            bindings.append((pat, self.parse_expr("stmt")))
            if self.peek().kind != ";":
                break
            # One nested block per binding permits repeated names.
            semi = self.eat(";")
            self.edits.append((semi.pos, 1, "; ("))
        if self.peek().text != "in":
            raise nj.SyntaxErr("expected 'in' after let bindings")
        self.edits.append((self.eat("LOWER").pos, 2, ";"))
        body = self.parse_expr()
        last = self.tokens[self.i - 1]
        self.edits.append((last.pos + len(last.text), 0, ")" * len(bindings)))
        for pat, rhs in reversed(bindings):
            body = nj.App(nj.Lam(pat, body), rhs)
        return body


def migrate(source: str, *, tabs: bool = False) -> str:
    renamed = swap_assignments(source, tabs=tabs)
    if tabs:
        # Layout uses the native reader. Refuse ambiguous or incomplete input.
        newfoundjson.from_tabs(renamed)
        return renamed
    parser = LegacyParser(renamed)
    original = parser.parse_program()
    pieces = []
    start = 0
    for pos, length, text in sorted(parser.edits):
        pieces.extend((renamed[start:pos], text))
        start = pos + length
    result = "".join(pieces) + renamed[start:]
    if not nj._same_syntax(original, nj.Parser(nj.lex(result)).parse_program()):
        raise nj.SyntaxErr("migration would change the program")
    return result


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("file", type=Path)
    path = cli.parse_args().file
    try:
        sys.stdout.write(migrate(path.read_text(encoding="utf-8"), tabs=path.suffix == ".nfjt"))
    except (nj.NewfoundJSONErr, newfoundjson.NewfoundJSONError, OSError, ValueError, RecursionError) as error:
        cli.exit(1, f"Could not migrate {path}: {error}\n")
