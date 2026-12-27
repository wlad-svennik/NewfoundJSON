# Tab syntax

Run these from the repository root after `./native/build.sh`. If you installed
the Python wheel, use `nfj` in place of `./native/nfj`.

```sh
./native/nfj examples/fibonacci.nfjt
./native/nfj --pretty examples/failover.nfjt
./native/nfj --check-only examples/failover.nfjt
./native/nfj --tabs-html examples/failover.nfjt > failover.html
./native/nfj --to-nfj examples/fibonacci.nfjt > fib.nfj
printf 'λx\nx + 1\n41\n' | ./native/nfj --tabs
```

The first command returns `21`. The last returns `42`. Open the HTML in a
browser to see each tab shaded pale blue. The preview preserves the tabs
when you copy the code. It also works on unfinished programs.

Use the actual [Fibonacci](../examples/fibonacci.nfjt) and
[failover](../examples/failover.nfjt) files for editing. In the diagrams
below, **→ stands for one literal tab**. All other indentation is spaces.
Set your editor to keep tabs. The displayed width of a tab is immaterial.

## Reading an application

```text
F
→x
```

This reads as `<F> x`. The result lives in the same column as `x`.
Only the leading tabs determine a column. Adding spaces after them leaves
all names and applications unchanged.

| First line | Second line | Third line | Ordinary syntax |
| --- | --- | --- | --- |
| `F G` | `→x` | | `<F> <G> x` |
| `F` | `G` | `→x` | `<F> <G> x` |
| `F` | `→G` | `→→x` | `<<F> G> x` |

The first two lines of a function can look like this.

```text
→λ$x
→$x
```

The parameter and the body both live in column 1. Completing the body
produces a function in column 0. Append `→42` to apply that function.
The parser knows precisely where the body ends, even when the function
itself is computed.

A built-in `Flatten` call must occupy a complete global right-hand side
or the final result. This example removes two array layers in two steps
and returns `[1, 2, 3]`.

```text
A := Flatten
→[[[1]], [], [[2, 3]]]
Flatten
→A
```

## Namespaces in free layout

In this example the two parameters have the same spelling.

```text
APPLY :=
→λ$x
→→λ$x
→$x
→→$x

APPLY
→{n: n + 1}
→→41
```

The first occurrence in the body resolves to the outer parameter and
the second to the inner parameter. The result is `42`. The reader qualifies
each high name by column before handing the expression to the ordinary
parser. You can see these names (such as `$t1_x` and `$t2_x`) in
`--to-nfj` output and rendered closures. Shadowing within a column is lexical.

A low name such as `x` is visible at every column in its scope. It can
only receive finitary JSON at runtime. An earlier global definition can
start at a different column at each use.

## Writing free layout

- A line starts with zero or more tabs, then optional spaces. A tab
  interleaved with the code or after a leading space is an error.
  Blank lines and `--` comments are ignored. Strings use JSON escapes.
- A definition starts with `NAME :=`. A semicolon ends it explicitly.
  Otherwise the first new line at column zero after a complete RHS layout
  begins the next definition or the result. Indent a whole RHS by an extra
  tab if its continuation would start at such a boundary. Each closed
  definition infers its own root column.
- `λ` takes one name or tuple pattern on the same line. Its body can start
  immediately or on the next line. Each application places the function
  one column to the left of its argument. Several successive heads in the
  same column can share a line.
- Commas, field labels, assignments and block separators delimit expression
  slots. A field key labels the first line of its value. A complete **value**
  in an object is one column inside the opening brace. Its first function
  can therefore be level with the brace, as in `PROXY`.
- Use `:=` for initial bindings and `=` for updates. Within a single column,
  the [ordinary line-break rules](../README.md#line-breaks-and-formatting)
  also apply to `if` and `for` blocks. A prefix call or unary minus may
  start the result on a fresh line.
- Parentheses and arrays preserve the column. So do `for` bodies. Use
  spaces for the extra visual indent inside a loop. A closing delimiter
  on a fresh line must align with its opener in tabs.
- Inline brackets supply the ordinary shifts. Braces increase the column
  by one and angle brackets decrease it by one. A fresh line supplies
  its own **absolute** tab count. An inline arithmetic expression such as
  `x + 1` stays together. Use the ordinary explicit syntax for infix calls
  and parentheses to delimit more complex operands.
- The filename suffix `.nfjt` selects the reader. Use `--tabs` with
  standard input, `-e` or a file of another name. The line-oriented
  `--batch` protocol is reserved for ordinary source.

## Converting any stratified program

```sh
./native/nfj --to-tabs examples/fibonacci.nfj > generated.nfjt
./native/nfj generated.nfjt          # 21
./native/nfj --to-nfj generated.nfjt
```

`--to-tabs` checks scope and `Flatten` placement, including every unused
definition. It does no evaluation or static purity check. This
means you can also translate a stratified expression such as `1/0`.

The printer uses a fully aligned form. For instance, `2<GT>1` becomes

```text
→2
(GT)
→1
```

This is an additional rule in the file reader. Stepping one tab left
onto `(` starts a function, and stepping right immediately after `)`
ends it. The parentheses alone would be ordinary grouping. This works
for both prefix and infix application, including computed functions.
A brace opens a row one tab further right and its matching brace returns
to the preceding level. These shifts ignore quoted text and comments.
The printer chooses the smallest starting column that keeps all columns
nonnegative.

Keep the leading tabs **even on otherwise empty lines** in generated
files. A prefix call at the very start needs such a row to set the
initial column. Existing line breaks retain the current column. A tab
in ordinary whitespace becomes a space and a carriage return becomes
a line feed. The printer preserves comments and escape spellings.

The reader first checks for this exact arrangement of rows and a
well-scoped ordinary expansion. If both checks succeed, it keeps all
original variable names, including shadowed high names. Otherwise it
uses the free layout rules above, including column qualification.
For concise handwritten code you can continue to use `λ` and juxtaposition.

## Pasting snippets and editor setup

When editing `.nfjt` files, `--paste-tabs COL` converts an ordinary `.nfj`
snippet or shifts an existing `.nfjt` snippet so its root expression aligns at
tab column `COL`, preserving post-tab spaces and comments without emitting
tabs-only lines:

```sh
./native/nfj --paste-tabs 1 examples/fibonacci.nfj
./native/nfj --reindent-tabs 2 examples/fibonacci.nfjt
```

Use `--reindent-tabs COL` to shift the minimum leading tab count of a `.nfjt`
block directly to `COL`. For VS Code, see
[editors/vscode-nfj](../editors/vscode-nfj/README.md), which configures
literal tabs, disables trailing-whitespace trimming on `.nfjt`, keeps the
current `\t` prefix plus `+2` spaces on `Enter` after `(` and `[`, and binds
**Paste & Re-Align to Current Tab Column** (`Ctrl+Shift+V` / `Cmd+Shift+V`).

## Using existing tools

`--to-nfj` translates without evaluating or requiring a closed program.
Use it before passing a layout file to the existing cost and depth checkers.
Those bounds concern the translated source. The cost of the layout reader
is outside the bounds.

```python
from pathlib import Path
import newfoundjson as nfj

ordinary = nfj.from_tabs(Path("examples/fibonacci.nfjt").read_text())
assert nfj.infer_depth(ordinary) == 2
assert nfj.evaluate(ordinary, max_depth=2) == 21
```

The Python prototype also accepts `python3 NewfoundJSON.py examples/fibonacci.nfjt`
and `run(source, tabs=True)`. These modes call the built Lean reader.
Ordinary Python mode remains standalone. Use trusted layout source.
The Python sandbox budget applies only after translation.

## Proofs

Build with Lean 4.19.0. `./native/verify.sh` rechecks the proofs with
`--trust=0` and runs the interpreter comparisons and layout tests.

1. [TabGrammar.lean](TabGrammar.lean) defines an independent printing grammar.
   Application concatenates two streams. It introduces no opening or closing
   marker. `parse_iff` proves that the stack reader succeeds exactly for an
   emitted stream, recovering both tree and column. `unique_boundary` also
   proves uniqueness of a subterm and its remaining input at a known column.
2. [Layout.lean](Layout.lean) uses a grammar request at every implicit
   expression boundary, including nested groups. `Derives.read` permits
   **any** tree emitting the required stream. `source_unambiguous` proves
   that each source has at most one expansion and one named program.
   `read_iff` connects those derivations to the executable reader.
   Lexing, punctuation, declaration priority and ordinary precedence use
   their deterministic Lean definitions as the specification.
3. [LayoutProof.lean](LayoutProof.lean) gives lexical scope rules for the
   expanded syntax. `checkSource_iff` relates the executable check to those
   rules. `strong_normalisation` covers every linked definition, including
   unused ones, and the expanded result. `no_infinite_reduction` excludes
   every infinite reduction sequence under the [formal semantics](../lean/README.md).
   Neither theorem assumes static purity, a successful run or a cost certificate.
4. [CLI.lean](CLI.lean) proves `evalTabs_sound` for successful runs.
   The evaluator checks placement and uses the same eager flattening rules
   as the ordinary frontend. [LayoutExport.lean](LayoutExport.lean) proves
   that every successful `--to-nfj` export parses back to the same named program.
5. [TabCore.lean](TabCore.lean) proves `program_roundtrip` for every
   `InOrder` core program. Each delimited expression slot uses the original
   [stack parser](TabGrammar.lean). Applications print by concatenation,
   with the function one column left of the argument. The proof covers
   all slots of objects and arrays, tuple binders, globals, low names
   and primitives including `Fold`. Its representation is a list of
   slots with lexical payloads.
6. [TabRows.lean](TabRows.lean) and [TabComplete.lean](TabComplete.lean)
   prove a separate round trip for actual files using the aligned form.
   For any ordinary source parsing to definitions `ds` and expression `e`,
   `every_stratified_program` takes a derivation of `InOrder noNames ds e`
   and constructs a well-scoped tab spelling of exactly `ds` and `e`.
   `tab_complete` also proves exact token recovery and identical evaluation
   outcomes, including errors, for the scope-only printer.
   `successful_export` proves that every successfully evaluated program
   passes the extra placement check in `--to-tabs` and keeps its value.
   The physical text theorem uses the extended reader, while the core
   theorem only uses the original implicit grammar.

The reduction relation permits reduction under lambdas. Low pattern matching
still requires data and `Fold` visits a finite array. A stuck term can be
a normal form. The interpreter retains its additional static purity checks
and may report errors. The model abstracts scalar payloads and object keys.
