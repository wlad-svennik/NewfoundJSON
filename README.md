# [NewfoundJSON](https://github.com/wlad-svennik/NewfoundJSON)

NewfoundJSON extends JSON with higher-order functions. For supported
transformations, **you can bound output bytes and evaluation work before
seeing the data**. The checker takes a program and an input schema.
Lean proves the work bound even on evaluation errors and the byte bound
for every successful result.

[Paper on the core language](paper/NewfoundJSON.pdf) · [Global Flatten](#flatten) · [Python API](newfoundjson/README.md) · [Native Lean interpreter](native/README.md) · [Tab syntax](native/TABS.md) · [14 transformations](research/output-size/WORK.md) · [Polynomial work](research/duplication-depth/) · [Level-span hierarchy](research/level-span/)

## How fast can a loop’s result grow?

Start with `a := 2` and process the items `[3,4]` from left to right.

```text
(a := 2; for x in [3,4] (a = a*(x+1)+1); a)
```

The first step gives $2 \times 4 + 1 = 9$. The second gives
$9 \times 5 + 1 = 46$. Each multiplier depends only on the current item.
[Lean proves](research/duplication-depth/Recurrences.lean) that the
accumulator gains at most `bits(x) + 2` magnitude bits per step, even for
negative inputs. Change the update to `a = a*a` and the loop still
terminates, but after $n$ steps its result needs $2^n+1$ bits.

The [duplication-depth checker](research/duplication-depth/#fold) tracks
successive copies along a computation. Here are its results for loops
over two or more literal items.

| Update | Minimum depth | Magnitude bits after $n$ steps |
| --- | --- | --- |
| `a = a*(x+1)+1` | Depth 1 | Linear in total input bits |
| `[a,b] = [b,a+b]` from `[0,1]` | Depth 2 | At most $n+1$ per component |
| `a = a*a` from `2` | Rejected at every depth | Exactly $2^n+1$ |

The [Python package](newfoundjson/README.md#certify-a-self-contained-program)
includes this checker. Ask for the minimum depth without evaluation, or
require a certificate when running the program.

```python
import newfoundjson as nfj

loop = "(a:=2; for x in [3,4] (a=a*(x+1)+1); a)"
print(nfj.infer_depth(loop))              # 1
print(nfj.evaluate(loop, max_depth=1))    # 46
```

The installed command `nfj-depth --infer examples/fibonacci.nfj` prints
`2`. Use `nfj-depth -d 2 examples/fibonacci.nfj` to check and run it.
If certification fails, the command refuses to run the program.
In Python, `evaluate` without a depth limit keeps its ordinary behaviour.

For programs it accepts at a fixed depth, the checker certifies **polynomial
work and intermediate sizes** in the [native cost model](research/duplication-depth/native-transfer/).
A separate [hierarchy theorem](research/level-span/) shows how the range of
stratification levels controls growth for a fixed program. Each level
beyond span 1 permits another exponential. Stratification, inspired by
Quine’s *New Foundations*, also guarantees termination.
[Lean proof](lean/NewfoundJSON.lean) · [How to check it](lean/README.md#check-it)

For a specific byte limit or work quota, use the schema checker below.

## How many bytes can a transformation return?

The [output-size checker](research/output-size/) computes a worst-case bound
from a program and its input schema before it sees any data. For the
[order export](research/output-size/examples/01-orders/), **84 items fit
in 256 KiB**. An 85-item order can exceed that limit. Lean proves the
[byte guarantee](research/output-size/GateSize.lean) for every successful
payload returned by an admitted plan.

Install the [Python package](newfoundjson/README.md) with
`python3 -m pip install .` from this checkout using Lean 4.19.0, or install
a compatible wheel. The following plan adds one cent to each price.

```python
import newfoundjson as nfj

prices = {"type": "array", "maxItems": 8,
          "items": {"type": "integer", "x-maxEncodedBytes": 3}}

with nfj.compile("<<Map> {price: price + 1}> INPUT", prices,
                 max_output_bytes=64, max_work=300) as plan:
    print(plan.bounds.output_bytes, plan.bounds.work)  # 56 274
    print(plan.run([19, 49]))                         # [20, 50]
```

## How much work will a transformation take?

The [cost checker](research/output-size/README.md#execution-cost) accounts
for the program itself. Moving one warehouse lookup outside a loop changes
which version of the same stock export fits a 12,000-unit quota.

| Stock export | Work bound for up to n rows | At 120 rows | Output bound |
| --- | ---: | ---: | ---: |
| [Original](research/output-size/examples/04-stock/transform.nfj) | 18n² + 103n + 27 | 271,587 | 13,440 bytes |
| [Cached lookup](research/output-size/examples/04-stock/cached.nfj) | 95n + 39 | 11,439 | 13,440 bytes |

The same input attains both work bounds. The [Lean proof](research/output-size/ExecutionCost.lean)
covers success and evaluation errors. Work units count evaluator operations.
CPU time, memory, parsing and rendering are outside the guarantee.

[14 measured transformations](research/output-size/WORK.md) · [Tight byte bounds](research/output-size/DEMOS.md) · [Keys and Join](#keys-and-join) · [Flatten](#flatten) · [Callback results](#callback-results) · [Filter](#filter) · [Local updates](#local-updates) · [Fold](#fold) · [Native correspondence](research/output-size/NativeWork.lean)

## What happens when your backup fails?

Your proxy normally sends `/orders` to London. If London goes down, Frankfurt
takes over. If Frankfurt goes down too, how do you get those requests to Dublin?

In NewfoundJSON, a JSON object doubles as a function. Write
`NO_LON <THEN> NO_FRA` to apply the two redirects in order.

[examples/failover.nfj](examples/failover.nfj) generates three proxy configurations
from one set of routes. Run it with `python3 NewfoundJSON.py --pretty examples/failover.nfj`.

```text
THEN := {[$f, $g]: {x: <$g> <$f> x}};

ORIGIN := {
  "lon": "https://lon.example.com",
  "fra": "https://fra.example.com",
  "dub": "https://dub.example.com"
};

NO_LON := {"lon": "fra", r: r};
NO_FRA := {"fra": "dub", r: r};

PROXY := {$resolve: {
  "/orders":  <$resolve> "lon",
  "/returns": <$resolve> "lon",
  "/search":  <$resolve> "fra",
  "/images":  <$resolve> "dub"
}};

{
  "normal":     <PROXY> ORIGIN,
  "londonDown": <PROXY> (NO_LON <THEN> ORIGIN),
  "bothDown":   <PROXY> (NO_LON <THEN> NO_FRA <THEN> ORIGIN)
}
```

Each configuration maps paths to full URLs. Here are the destination cities.

| Route | Normal | London down | Both down |
| --- | --- | --- | --- |
| `/orders` | London | Frankfurt | Dublin |
| `/returns` | London | Frankfurt | Dublin |
| `/search` | Frankfurt | Frankfurt | Dublin |
| `/images` | Dublin | Dublin | Dublin |

`PROXY` takes a function that turns a region code into a URL. Normally that
function is just the JSON object `ORIGIN`. For example, `<ORIGIN> "lon"` looks up
London’s URL. Each failover rule redirects one region and leaves the others
alone thanks to the fallback `r: r`.

**Why compose the rules?** Merging the two redirects would leave `"lon"` pointing
to `"fra"`. With `THEN`, the result of each lookup becomes the input to the next.
For `/orders`, the full chain is `"lon"` → `"fra"` → `"dub"` → `"https://dub.example.com"`.

Add a route to `PROXY` once and it appears in all three configurations.

## What happens if you apply `TWICE` to `Map`?

Suppose each cell in a grid holds a compass direction. How do you reverse
every direction while leaving the cells in place?

```text
TWICE := {$f: {$x: <$f> <$f> $x}};

RIGHT := {"N":"E", "E":"S", "S":"W", "W":"N"};

OPPOSITE := <TWICE> RIGHT;
CELLS    := <TWICE> Map;

<<CELLS> OPPOSITE> [
  ["N", "N", "E"],
  ["W", "S", "E"]
]
```

The result is

```json
[
  ["S", "S", "W"],
  ["E", "N", "W"]
]
```

The same Church numeral, `TWICE`, does two different jobs.

- `<TWICE> RIGHT` turns a quarter-turn into a half-turn. `RIGHT` is an ordinary JSON object. Two lookups take you from north to east to south.
- `<TWICE> Map` turns a map over a list into a map over a matrix. The outer `Map` visits each row and the inner `Map` visits each cell in that row.

**Prefix application associates to the right.** `<f> <g> x` means `<f> (<g> x)`.
So `<RIGHT> <RIGHT> "N"` returns `"S"`. To apply `f` to `g` first and then
apply the result to `x`, write `<<f> g> x`.

### What if you apply `TWICE` to itself?

Four quarter-turns bring you back to where you started.

```text
TWICE := {$f: {$x: <$f> <$f> $x}};
RIGHT := {"N":"E", "E":"S", "S":"W", "W":"N"};

FOUR := <TWICE> TWICE;
<<FOUR> RIGHT> "N"  -- "N"
```

Each occurrence of the global `TWICE` can start at its own level.
Try `{$t: <$t> $t}` and the checker rejects it. The two uses of the local
`$t` must share a level, but only one sits inside `<...>`.
See [level polymorphism](#level-polymorphism).

## The stratification rule

NewfoundJSON uses **stratification**. Each high variable (`$x`) is bound at an integer level, and every use must occur at that same level.

A **finitary** value is a number, string, boolean, `null`, an array of
finitary values, or an object with finitary fields and no fallback.

For example, `{"a": 1}` is finitary even though you can use it as a
lookup function. Adding a fallback, as in `{"a": 1, x: x}`, makes it
non-finitary.

- `{"key": expr}` — standard JSON object.
- `{expr}` — return a [finitary result from one level lower](#callback-results).
- `{x: expr}` — **low** lambda. Its parameter accepts only finitary values and can occur at any level.
- `{$x: expr}` — **high** lambda (accepts any value, including lambdas; subject to the level rule).
- `<f> x` — applies `f` (a lambda or JSON object) to `x`.
- `UPPER` — **global** definition (acyclic; shifts uniformly to fit any call site).

You can check stratification in one left-to-right pass. Start at level `0` and ignore strings and comments.

- `{` lowers the level by one and `}` raises it by one.
- `<` raises the level by one and `>` lowers it by one.
- `()` and `[]` leave the level unchanged, including the body of a [`for` loop](#local-updates).

In `{$x: $x}`, both occurrences of `$x` are at level `-1`. In `{$x: <$x> $x}`, the `<` raises the first use to level `0`, so the checker rejects it.

```text
{$x: <$x> $x}                           -- REJECTED: $x bound at -1, used at 0 and -1
{$f: {$x: <$f> <$f> $x}}                -- ACCEPTED: $f at -1, $x at -2 (Church 2)
<{p: {"host": "api", "port": p}}> 8080  -- ACCEPTED: low var p ignores level shifts
```

See [Stratification](#stratification) for level polymorphism and the full rules.

## Quick start

Use `.nfj` for NewfoundJSON source files. Both interpreters also accept an expression with `-e` or a program on standard input.

### Native Lean interpreter

With Bash and Lean 4.19.0 installed, build and run the failover example from the directory containing this README.

```bash
./native/build.sh
./native/nfj --pretty examples/failover.nfj
```

The compiled executable runs without Python. On the [failover benchmark](native/README.md#performance) it was 5.2× faster than the Python prototype with both processes running, and 15.1× faster including startup. Use the native CLI for trusted inputs. The Python prototype provides `--sandbox`.

### Python prototype

[NewfoundJSON.py](NewfoundJSON.py) requires Python 3.10+ and uses only the standard library.

```bash
python3 NewfoundJSON.py -e 'p := 8080; {"host": "localhost", "port": p}' --pretty
python3 NewfoundJSON.py --check-only examples/failover.nfj
python3 NewfoundJSON.py --pretty examples/failover.nfj
python3 NewfoundJSON.py --self-test
python3 -m unittest discover -s tests
```

The first command outputs:

```json
{
  "host": "localhost",
  "port": 8080
}
```

Standard JSON is valid within Python’s nesting and numeric limits. Non-finite
numbers are rejected. A program consists of optional definitions
(`PORT := 8080;`) followed by a block or expression. Outside strings, `--`
starts a comment that ends at LF, CRLF or a bare CR.

Use angle brackets for **every lookup**. For example,
`m := {"net": {"port": 443}}; <<m> "net"> "port"` gives `443`. The two
opening angle brackets make both level shifts visible. A key containing
a dot is an ordinary string, so `<{"a.b": 1}> "a.b"` gives `1`.

### Line breaks and formatting

Separate steps with a semicolon or a newline. A complete assignment ends
before a new line starting with `<` or `-`. That line can be a prefix call
or a negative result. For example, these two lines return `true`.

```text
x := 1
<LT> [x, 2]
```

For a multiline subtraction or infix call, put the operator at the end
of the preceding line or group the expression in parentheses. A leading
`+`, `*`, `/`, `==` or `!=` always continues an unfinished calculation.

Run `nfj --fmt file.nfj` to print canonical source with explicit separators.
A multiline brace adds four spaces of indentation and an angle bracket
subtracts four. Parentheses and arrays leave indentation unchanged.
Depth can be negative. Lines at depth zero or below start at the left
margin. The [Lean formatter](native/Format.lean) checks that its output
parses to the same definitions and result expression.

### Migrating older programs

Use `:=` to introduce a global or local, `=` to update a local, and
`==` to compare values. To convert an older file that used `=` to
introduce names and `:=` for updates, run this from the repository root.

```sh
python3 tools/migrate.py old.nfj > converted.nfj
```

The [converter](tools/migrate.py) prints the result without evaluating it.
For ordinary source it also translates `let … in …` into scoped blocks and
checks the resulting syntax tree. For `.nfjt` it converts assignment signs
and checks the layout using the built native reader. Rewrite any legacy
`let … in …` in a tab file as a block first. Only run the converter on
files using the old convention.

## Tab syntax

You can also write a program with **leading tabs for stratification and
spaces for ordinary indentation**. In [Fibonacci](examples/fibonacci.nfjt)
the loop body moves two spaces to the right and stays at the same level.
In [failover](examples/failover.nfjt) the two functions in `PROXY THEN`
share a level and their argument is one tab further in.

```sh
./native/nfj examples/fibonacci.nfjt                  # 21
./native/nfj --pretty examples/failover.nfjt
./native/nfj --tabs-html examples/failover.nfjt > failover.html
./native/nfj --to-tabs examples/failover.nfj > generated.nfjt
```

Use `--tabs` for standard input, or `--to-nfj` to inspect the ordinary
NewfoundJSON expansion. **Every stratified ordinary program has a tab
representation.** [The Lean proof](native/TabComplete.lean) shows that
`--to-tabs` preserves the tokens, all definitions, variable names and
the result expression. The [syntax guide](native/TABS.md) explains the
generated form and links the uniqueness and strong normalisation proofs.
For ordinary `.nfj` files, see [line breaks and formatting](#line-breaks-and-formatting).

## Callback results

How do you take a function, call it, and return the answer directly?

```text
AT1 := {$f: {<$f> 1}};
<AT1> {n: n + 1}  -- 2
```

The shorter `{$f: <$f> 1}` fails. The parameter is bound at level −1,
and the angle bracket puts its use at 0. In `{$f: {<$f> 1}}` the inner
brace takes us down one level before `<` takes us back up. Both
occurrences of `$f` now sit at −1.

**`{e}` evaluates `e` one level down and returns its value unchanged if
it is finitary JSON.** You can put the result in an array or give it a
plain local name.

```text
$f := {n: n + 1}; y := {<$f> 1}; [y, {<$f> y}]  -- [2, 3]
```

If you need the same result at several depths, call the function once
and bind the result to a low local. The single brace around the call
balances its angle bracket. The local `y` can then appear at either depth.

```text
DISTRIBUTE := {$f: y := {<$f> 1}; {"a": {"b": y}, "c": y}}
<DISTRIBUTE> {n: n + 1}  -- {"a": {"b": 2}, "c": 2}
```

The check happens at runtime. A function, an object with a fallback, or
a container holding either causes an error. A plain JSON lookup table
passes. The checker still rejects `{$x: {<$x> $x}}` because the two uses
of `$x` are at different levels.

A colon still introduces a field or a binder. `{}` is the empty object,
`{"id": 7}` is an object and `{[1, 2]}` returns the array `[1, 2]`.

Both parsers put `e` in a single object field, bind the object to a
private low variable and look up that field. The existing low binder
checks the whole value before lookup. Lean proves [the exact result and
level rules](research/level-span/Promotion.lean). For the
[complexity hierarchy](#implicit-computational-complexity) this expansion
uses levels *k* − 1 and *k* + 1 around the result level *k*.

## Local bindings

Use `x := expression` to introduce a local name inside `( ... )` blocks,
`{ pat: ... }` function bodies, or at the top level of a program. Separate
steps with `;` or a newline.

**Sequential bindings.** Each expression can use the names introduced before it.

```text
port := 443
secure := port == 443
host := "localhost"
{"host": host, "port": port, "tls": secure}
```

This returns `{"host": "localhost", "port": 443, "tls": true}`. To change an
already-bound local in the same block, use `=` (`x := 3; x = x+1; x` reads the
old `x` and finishes with `4`), while `==` tests equality.

**Simultaneous bindings and updates.** Use a tuple pattern to unpack an array.
The entire right-hand side is evaluated before any of the new names
come into scope. That lets you swap two values in one step.

```text
x := 3; y := 4; [x, y] = [y, x]; [x, y]
```

This returns `[4, 3]`. Patterns can nest, must match the array shape
and cannot bind the same name twice within one pattern.

You can mix low and high variables in a pattern.

```text
[$f, x] := [{n: n + 1}, 41]; {"answer": <$f> x}
```

This returns `{"answer": 42}`. The opening brace lowers the level by one
and `<` raises it again, so `$f` is used at its binding level.

Both parsers translate `p := e; b` to `<{p: b}> (e)`. A sequence
becomes nested applications, and each tuple pattern stays together.
Low variables still require finitary values. High variables still obey
stratification. Use parentheses inside arithmetic or call arguments, as in
`2 * (x := 3; x+4)`.

## Local updates

A parenthesised block is an expression. Give a local its initial value with
`:=`, update it with `=` and finish with the value you want. For example,
this adds up prices and counts them in one pass.

```text
INPUT := [120, 80, 30];

(
  total := 0;
  count := 0;
  for price in INPUT (
    total = total + price;
    count = count + 1
  );
  {"total": total, "count": count}
)
```

The result is `{"total": 230, "count": 3}`. You can put the block anywhere
an expression goes. Ordinary parentheses like `(x + y)` still group expressions.

**Change several values together.** A tuple update evaluates the whole
right-hand side first. In [fibonacci.nfj](examples/fibonacci.nfj),
`a` receives the previous `b` while the new `b` uses both previous values.

```text
FIB := {ticks: (
  [a, b] := [0, 1];
  for _ in ticks ([a, b] = [b, a + b]);
  a
)};

<FIB> [0, 0, 0, 0, 0, 0, 0, 0]  -- 21
```

**Scope and order.** Separate steps with `;` or a newline. Loop and branch bodies consist of
steps and allow an optional final `;`. Use `if cond ( steps )`—with optional
`else if cond ( steps )` and `else ( steps )` branches—to update enclosing
locals conditionally; branches are lazy and omitted `else` branches preserve
previous values. A loop visits its array once,
left to right. Reassigning the source variable leaves the current traversal
unchanged. The item pattern is read-only. Each iteration gets fresh locals
and can update surrounding block locals. The body must contain at least
one such update.
On an empty array all the initial values survive.

Only names introduced with `:=` in the block or an enclosing loop scope
can be updated with `=`. A nested expression block can read surrounding values
and declare its own locals. Its updates stay inside it. Functions keep
the values they captured when created. For instance,
`(x:=3; $f:={n:x+n}; x=10; {"answer":<$f> 2})` gives `{"answer":5}`.

**Levels.** The parsers turn each binding and update into a lambda application.
A `for` becomes one [`Fold`](#fold), carrying just the variables the body
updates, in order of first write. A single variable travels directly.
Several travel together as a tuple. The step takes `[state, item]` and
returns the updated state. The usual purity and level checks apply to the
resulting expression. [Lean proves](research/level-span/State.lean) that
executing the resulting bindings agrees with updating a local store in
source order, with each tuple matched against one completed value.

A low name can hold only finitary data. When a loop updates a function
and a number together, their combined state contains a function. The
current purity check cannot extract a plain numeric local from that
computed tuple. Use two high locals, such as `$f` and `$n`, at the same
level. A function that is only read stays outside the tuple.

The inserted `Fold` is two levels above the surrounding expression. The
body stays at the surrounding level, so nested loops can reuse both levels.
[Lean checks this rule](research/level-span/Blocks.lean). See
[baskets.nfj](examples/baskets.nfj) for a nested loop with a fresh subtotal
per basket, and [the hierarchy](research/level-span/#mutable-functions)
for a loop that updates a function.

## Functions and lookups

| Expression | Result | Operation |
| --- | --- | --- |
| `<{x: x + 1}> 4` | `5` | Function application |
| `<{"prod": 443, env: 8080}> "dev"` | `8080` | Object lookup with fallback |
| `<{[x,y]: x - y}> [5,2]` | `3` | Pair destructuring |
| `<<Map> {x: x * x}> [2,3]` | `[4,9]` | Map over array |
| `<<Filter> {n: n <GT> 0}> [2,0,2]` | `[2,2]` | Keep positive numbers |
| `<Flatten> [[1,1],[],[[2]]]` | `[1,1,[2]]` | Concatenate one layer at the top level |
| `<<Fold> {[a,x]: a - x}> [10,[2,3]]` | `5` | Left fold, (10 − 2) − 3 |
| `{"a":1} <Merge> {"a":2}` | `{"a":2}` | Recursive right-biased merge |
| `<If> [true, 7, 1/0]` | `7` | Lazy conditional |

`a <f> b` desugars to `<f> [a,b]`. Precedence (lowest to highest): `<Or>`, `<And>`, comparisons (`==`, `!=`, `<LT>`, `<GT>`, `<LE>`, `<GE>`), `+`/`-`, `*`/`/`, other infix calls, prefix calls and unary `-`. Negate booleans with `<Not> x`. `And` and `Or` short-circuit.

`==` and `!=` ignore object key order (recursively) and use the last value for duplicate keys. Arrays are ordered; booleans and numbers are distinct.

```text
[
  {"a":1,"b":2} == {"b":2,"a":1},  -- true
  [1,2] == [2,1],                  -- false
  [true] == [1]                    -- false
]
```

## Flatten

The [paper](paper/NewfoundJSON.pdf) proves that the language without
`Flatten` cannot produce a flat array of $m^2$ zeros on every input of
length $m$. One global flattening suffices. Build a row and repeat it
once per item. With three items this returns nine zeros.

```text
INPUT := ["A","B","C"];
ROW := <<Map> {x: 0}> INPUT;
<Flatten> <<Map> {x: ROW}> INPUT
```

`<Flatten> rows` must be **the whole right-hand side of a global
definition or the whole final result**. The argument can use earlier
globals, local bindings, maps, filters and folds. Each row must be an
array. Flattening preserves order and duplicates, skips empty rows and
leaves deeper arrays intact. A malformed row gives an evaluation error
even if the global is never read.

The [ordered pairs example](examples/pairs.nfj) uses the result in a
filter. The two maps produce three rows of three pairs. Flattening keeps
the pairs intact, then the filter removes the diagonal.

```text
INPUT := ["A","B","C"];
PAIRS := <Flatten> <<Map> {x: <<Map> {y: [x,y]}> INPUT}> INPUT;
<<Filter> {[x,y]: x != y}> PAIRS
```

```json
[["A","B"],["A","C"],["B","A"],["B","C"],["C","A"],["C","B"]]
```

You can reuse `PAIRS` anywhere a global is allowed. To remove another
layer, flatten that global in a later definition or as the final result.
The infix spelling `a <Flatten> b` means `<Flatten> [a,b]` and has the
same restriction. An earlier user definition named `Flatten` takes precedence.

The checker rejects `F := Flatten`, `[<Flatten> rows]` and calls inside
callbacks, even in dead branches. In particular, a fold step cannot double
its accumulator with `<Flatten> [a,a]`. Each occurrence runs at most once
per program run. If there are at most $M$ rows of at most $M$ entries,
one flattening gives at most $M^2$ entries. [Lean proves the sharp bound
for any number of flattenings](research/level-span/#global-flatten)
and shows that the level-span hierarchy stays strict.

Both interpreters support this rule. The separate duplication-depth and
schema checkers currently decline programs using the built-in `Flatten`.

## Keys and Join

Which services are down? The [service report](examples/services.nfj)
uses the names already present in the input.

```text
SERVICES := {"billing": "up", "search": "down", "files": "down"};
names := <Keys> SERVICES;
down := <<Filter> {name: <SERVICES> name == "down"}> names;
<Join> [", ", down]
```

The result is `"search, files"`. An empty selection produces `""`.

* `<Keys> object` returns each explicit field name once, in order of first
  appearance. A fallback contributes no names and is never called. For
  `{"b":1,"a":2,"b":3}` the names are `["b","a"]` and looking up `"b"`
  returns `3`. Two objects can compare equal and list their keys in
  different orders.
* `<Join> [separator, strings]` inserts the separator between adjacent
  strings. The separator and every array element must be strings.
  An empty string is an ordinary element, so
  `<Join> ["/", ["a","","b"]]` returns `"a//b"`.

An earlier definition named `Keys` or `Join` takes precedence. Both
operations use ordinary application. The [level-span proof](research/level-span/)
covers both, including a computed separator.

The [schema checker](research/output-size/README.md#enumerating-keys-and-joining-strings)
can bound work and encoded output bytes for both operations. It can
certify `<Join> ["/", <Keys> INPUT]` on a bounded data object. Closed
records use the field order in the schema. For now it declines `Map`
directly over a `Keys` result, objects with a callable fallback as input
to `Keys`, and `Join` when the two argument positions are opaque.
The separate duplication-depth checker declines both primitives.

## Filter

`<<Filter> predicate> items` keeps the original items for which the
predicate returns `true`, in order and with duplicates. Each test must
return a Boolean. An empty array returns `[]` without calling the predicate.

```text
POSITIVE := <Filter> {n: n <GT> 0};
<<Map> POSITIVE> [[3, 0, 3], [], [-2, 4]]  -- [[3, 3], [], [4]]
```

Like `Map`, `Filter` accepts functions and lookup tables. In
[paid.nfj](examples/paid.nfj) a callback chooses which orders to keep.

```text
ORDERS := [
  {"id": 17, "paid": true},
  {"id": 19, "paid": false},
  {"id": 23, "paid": true}
];

KEEP := {$test: {<<Filter> $test> ORDERS}};

<KEEP> {order: <order> "paid"}
```

The result contains orders 17 and 23. The inner braces let `KEEP` return
the selected array directly.

The [work and byte checker](research/output-size/README.md#filter)
allows for every item surviving and charges every predicate call.
`Filter` has the same level span as `Map` with the same operands.
[Lean proves](research/level-span/Builtin.lean) that the output is
bounded by the input array and that the tests fit the existing iteration
bound. A previously defined global named `Filter` keeps its meaning.

## Fold

`<<Fold> step> [seed, items]` starts with `seed`. For each item, it calls
`<step> [accumulator, item]` and keeps the result for the next call.
An empty array returns the seed. Like `Map`, `Fold` is a function. You can
pass it to another function, name a partial application or nest it in
another expression.

In [subtotals.nfj](examples/subtotals.nfj), the same partial application
sums each basket and then the subtotals.

```text
SUM := <Fold> {[total, x]: total + x};
BASKETS := [[120, 80], [], [30, 20, 10]];
SUBTOTALS := <<Map> {xs: <SUM> [0, xs]}> BASKETS;
{"subtotals": SUBTOTALS, "total": <SUM> [0, SUBTOTALS]}
```

The result is `{"subtotals": [200, 0, 60], "total": 260}`.
You can also write `0 <SUM> xs` for `<SUM> [0, xs]`.

**Why the pair matters.** Suppose the result is at level *k*. Square
brackets keep the seed, accumulator and item at *k*. The callback sits at
*k* + 1 and `Fold` at *k* + 2. Every iteration therefore returns a value
at exactly the level needed for the next iteration. No exception to the
stratification rule is needed. Even a function can be the accumulator.
This example keeps the last function and applies it to 10, giving 13.

```text
<<<Fold> {[$a,$x]: $x}> [{z:z}, [{v:v*2}, {v:v+3}]]> 10
```

The [work and byte checker](research/output-size/README.md#bounded-left-fold)
can certify folds over bounded arrays with JSON accumulators, including
nested folds. It checks at most 4,096 positions per fold. This planning
limit does not apply to ordinary evaluation.

The [duplication-depth checker](research/duplication-depth/#fold) certifies
the [Fibonacci loop](examples/fibonacci.nfj) at depth 2. Its update
`[a,b] = [b,a+b]` uses `b` twice, but the sum needs at most one more
bit than the wider operand. Starting from `[0,1]`, eight turns return `21`.

Repeated squaring behaves differently. Starting from `2`, after $n$ turns
`a = a*a` needs $2^n+1$ bits. [Lean proves](research/duplication-depth/Recurrences.lean)
both width bounds and rules out a certificate at any depth for the direct
squaring fold with a literal seed and nonempty array. The checker also
rejects `[a,a]` as a repeating step because it doubles the whole value.

The checker follows the [product rule](research/duplication-depth/#mixed-arithmetic)
through local bindings. For example, `<<Fold> {[a,x]: k:=x+1; a*k+1}> [2,[3,4]]`
certifies at depth 1. Changing `k:=x+1` to `k:=a+1` makes it fail.
The checker [shares one callback analysis](research/duplication-depth/#long-arrays)
across all items while charging every turn.

## Stratification

Because only `{`, `}`, `<`, and `>` affect the level counter, data structures and function bodies shift levels in lockstep:

```text
APPLY := {$f: {$x: <$f> $x}};
INC := {n: n + 1};
<<APPLY> INC> 41  -- 42
```

Here `$f` is bound at `-1` and `$x` at `-2`. Inside `<$f> $x`, `<` raises the level to `-1` for `$f`, and `>` returns it to `-2` for `$x`.

Low variables can occur at any level because they can only hold finitary values. This is analogous to strongly Cantorian sets in Quine’s *New Foundations*. Thus `{x: {"copy": x}}` is valid, while `{$x: {"copy": $x}}` is rejected (`$x` is bound at `-1` but used at `-2`).

### Why this blocks infinite loops

In the untyped lambda calculus, non-termination comes from self-application—most famously the $\Omega$ combinator, `<{$x: <$x> $x}> {$x: <$x> $x}`, which reduces to itself forever.

Stratification rules this out directly. In `<f> x`, the `<...>` brackets place `f` one level above `x`, so a local variable `$x` cannot be applied to itself without occupying two different levels at once (`0` and `-1`). Because the same holds for fixed-point combinators (like $Y$) and top-level definitions are acyclic, there is no way to build an unbounded recursive loop.

### Level polymorphism

Self-application fails for locals (`{$x: <$x> $x}` uses `$x` at `0` and `-1`) but works for globals:

```text
ID := {$x: $x};
<ID> ID  -- {$x: $x}
```

In `<ID> ID`, the first `ID` sits at level `1` and the second at `0`. Because top-level globals are acyclic and have no free locals, shifting all internal levels by a constant preserves every equality (in the spirit of Quine’s *typical ambiguity*), allowing each occurrence to start at its own level.

### Complexity and sign convention

The Python prototype checks levels in one pass over the parsed expression after expanding local bindings. It takes $O(N)$ expected time using a per-name stack of binding levels. A separate pass checks for finitary arguments to low parameters. Evaluation can take much longer. Internally, Python tracks `depth = -level`, so its error for `{$x: <$x> $x}` reports `bound at 1, used at 0` rather than `-1` and `0`.

### Implicit computational complexity

Fix the program and let its input grow. The difference between the
highest and lowest stratification levels, measured after expanding globals
and syntax such as `{e}` and `for`,
gives a [strict complexity hierarchy](research/level-span/). At spans 0
and 1, output size and evaluation work are polynomially bounded. At span 2,
a single `Fold` can produce $2^n$ leaves from an array of length $n$.
At span 3, a single `Fold` can produce $2^{2^n}$. Each further level adds
one exponential. Lean proves the [bound and matching examples](research/level-span/Hierarchy.lean)
and [strict inclusion at every level](research/level-span/Strict.lean)
for the core language. The [extended proof](research/level-span/FlattenHierarchy.lean)
preserves strictness with global `Flatten`. The [native bound](research/level-span/FlattenTransfer.lean)
covers successful executions on pure data under the [named syntax
assumptions](research/level-span/#what-lean-checks).

If the **source itself grows**, even span 1 permits exponential output.
In NewfoundJSON, you can use `$x` as often
as you like at its assigned level.

```text
DUP := {$x: [$x, $x]};
<DUP> <DUP> <DUP> 0
```

Square brackets leave the level unchanged, so both copies of `$x` are legal.
The result contains eight zeros. With $n$ calls, the interpreter has to print
$2^n$ zeros, even though the range of levels stays the same. The same example
works with `{x: [x, x]}`.

The [duplication-depth checker](research/duplication-depth/)
tracks how often a value or a function has been copied along each path.
The original zero undergoes three successive rounds of copying, so the
duplication depth here is 3.

```sh
nfj-depth --infer -e 'DUP := {$x: [$x, $x]}; <DUP> <DUP> <DUP> 0'
```

This prints `3` without evaluating the program. The optional `-d` flag sets the **maximum**
duplication depth. It defaults to 6, which covers all 73 programs in the
[example corpus](native/programs.json). With `-d 2`, the checker rejects this
example. The ordinary interpreters impose no such limit.

The compiled Lean checker [infers the minimum in one run](research/duplication-depth/native-transfer/INCREMENTAL.md#minimum-duplication-depth).
Lean proves that the checker accepts exactly the bounds at or above the number it prints.

At any fixed duplication depth, the
[Lean proof](research/duplication-depth/Certified.lean) gives polynomial bounds
on reduction steps and intermediate sizes in the formal model. The checker
also accepts `<TWICE> TWICE`, nested maps, [first-class filters](research/duplication-depth/#filter)
and [folds with mixed arithmetic](research/duplication-depth/#fold).
For instance, `<<Fold> {[a,x]:a+x}> [0,[1,2,3]]` needs depth 1. The step
runs three times, passing the running sum forward once each time.

```sh
nfj-depth --infer -e '<<Filter> Not> [true,false]'
nfj-depth --infer -e '[x]:=<<Filter> Not> [true,false]; [x,x]'
```

These print depths 1 and 2. The filter tests each item and may retain
it. The second program copies the survivor again. The checker tracks
the move from input position 1 to output position 0 without evaluating
the predicate.

The [checked native interpreter](research/duplication-depth/native-transfer/)
checks a certificate against the same Lean syntax tree it evaluates. At
fixed duplication depth, [one polynomial](research/duplication-depth/native-transfer/DegreeWork.lean)
bounds evaluation and rendering for all accepted programs in the
[source cost model](research/duplication-depth/native-transfer/PRIMITIVES.md).
This includes arithmetic on binary digits, substitution, object lookup,
merging and equality, even on error paths.

[Parsing and checking a certificate](research/duplication-depth/native-transfer/FRONTEND.md)
also take polynomial work in this model, even on rejected inputs. The
bound includes the size of the supplied certificate. A one-literal program
can have arbitrarily many unused certificate rows.

The [Lean generator](research/duplication-depth/native-transfer/GENERATION.md)
builds a certificate of polynomial size at fixed depth.
[Incremental inference](research/duplication-depth/native-transfer/INCREMENTAL.md)
needs no annotations. Lean proves it returns exactly the same certificate
or refusal as the reference generator for every input and depth. The
compiled checker can process a stream of programs in one session.
[One theorem](research/duplication-depth/native-transfer/SourceTime.lean) bounds
generation, verification, evaluation and rendering in the source length alone.
The number of lexer and grammar moves is linear in source length.
[Block expansion](research/duplication-depth/native-transfer/FRONTEND.md)
can produce a quadratic syntax tree. The grammar charge counts transitions,
excluding the internal cost of collecting and copying update targets.
Exact decimal float conversion adds at most quadratic work in the literal’s
length. The separate stratification and finitary checks and compiled
runtime costs remain outside the proof.

One aim of *implicit computational complexity* is to design language rules
that guarantee bounds on running time. For example, Kazushige Terui’s
[light affine lambda calculus](https://www.kurims.kyoto-u.ac.jp/~terui/lalcjournal.pdf)
restricts duplication. At any fixed depth, every reduction strategy normalises
terms in polynomial time.

For a close parallel to [level polymorphism](#level-polymorphism), see
[Proposition 4](https://arxiv.org/pdf/0801.1253#page=22) of Patrick Baillot
and Damiano Mazza’s *Linear Logic by Levels and Bounded Time Complexity*.
They show that the levels in a connected proof net are unique up to a uniform
shift. In `<ID> ID`, we can shift the levels of each copy of `ID` independently.

## Checks and limits

The [Lean proof](lean/NewfoundJSON.lean) establishes **strong normalisation** for the
[formal model](lean/README.md#formal-scope). Every reduction sequence from a stratified
expression ends, even when reducing inside a lambda. The model abstracts away
object keys and scalar values.

The [native evaluator](native/Engine.lean) uses this theorem to justify recursion
without a fuel limit. Lean proves that successful evaluations follow the named
rules. Ordinary expressions correspond to reductions in the formal model.
At global boundaries a [separate rule](native/FlattenRun.lean) concatenates
rows and [preserves normalisation](native/FlattenSafety.lean), including
for arrays of functions. See [what Lean proves](native/README.md#what-lean-proves)
for the precise scope. Compatibility with the Python prototype is tested
empirically.

Run `sh lean/check.sh` with Lean 4.19.0 to check the proof and all nine
[example certificates](lean/Certificates.lean). Run `./native/verify.sh` to rebuild the native
interpreter and compare it with the Python prototype. Run
`./research/level-span/verify.sh` for the promotion, growth and strictness proofs.

To test a packaged build, run the following from the repository root.
The [wheel test](tests/check_wheel.sh) installs the wheel in a temporary
environment, then exercises both Python APIs and both commands without
Lean or the checkout on the runtime search path.

```sh
python3 -m pip wheel --no-deps . -w dist
bash tests/check_wheel.sh dist/newfoundjson-0.5.0-*.whl
```

- **`--check-only`** checks scope, stratification and the restrictions on low parameters without evaluating the program. It prints `OK` on success. The result check in `{e}` and the Boolean checks in `Filter` run during evaluation. Both interpreters report runtime errors such as division by zero or a missing key on stderr and exit with status 1.
- **Laziness**: Programs can return functions (e.g., `{x: x + 1}`), and unchosen `If` branches are not evaluated (`<If> [true, 42, 1/0]` → `42`).
- **Checking for finitary values.** The static checker tracks one bit per expression and checks both branches of `If`. It can reject a call such as `<{n: n + 1}> (<{$x: $x}> 42)` even though the inner call would return a number; wrapping the callback result in [`{...}`](#callback-results) (`<{n: n + 1}> {<{$x: $x}> 42}`) defers that finitary check to runtime and passes `--check-only`. The interpreter also checks each low parameter at runtime. For example, `<<{$f: {z: <$f> {y: y}}}> {x: x}> null` passes the static checks, then fails when `x` receives a function.
- **`--sandbox` (Python only)**: Disallows `$` variables and enforces the default limits below. In Python, pass a fresh `Budget` to `run` per program to customize them.

| Resource | Default | Python field | CLI override |
| --- | ---: | --- | --- |
| Input UTF-8 bytes | 65,536 | `max_input_bytes` | |
| Tokens | 2,000 | `max_tokens` | |
| Delimiter nesting | 64 | `max_nesting` | |
| Evaluation steps | 5,000 | `max_steps` | `--max-steps` |
| Counted allocations in nodes | 20,000 | `max_alloc_nodes` | |
| Output nodes | 2,000 | `max_output_nodes` | `--max-output` |
| Evaluation depth | 128 | `max_eval_depth` | |
| Integer bits | 128 | `max_int_bits` | |
| Cumulative UTF-8 payload bytes returned by `Keys` and `Join` | 1,048,576 | `max_string_bytes` | |

The byte budget counts the UTF-8 payloads produced by those two operations.
JSON escaping and repeated use of the same value can make the printed result
larger. Use OS-level limits for memory and elapsed time on untrusted input.

## Checking the repository

Run `bash tools/check-all.sh` with Lean 4.19.0, Python 3.10 or later and
Node.js. The [GitHub workflow](.github/workflows/verify.yml) runs this
command on pushes and pull requests. It checks the core, the native
interpreter, the level hierarchy, both duplication-depth suites and the
schema checker. Build logs checked into this repository record a particular
run. Consult the workflow for the status of a specific commit.

## License and credit

Copyright © 2026 R. Gutin. Distributed under the [BSD 3-Clause License](LICENSE). Voluntary attribution to [NewfoundJSON by R. Gutin](https://github.com/wlad-svennik/NewfoundJSON) is appreciated in projects or publications.
