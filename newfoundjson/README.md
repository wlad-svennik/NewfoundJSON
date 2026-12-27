# NewfoundJSON for Python

Check a JSON transformation before any requests arrive. The package includes
the native Lean interpreter, the `nfj-depth` duplication-depth checker and
the `nfj-size` output and work checker. It requires Python 3.10 or later.
A matching platform wheel includes all three executables and needs no Lean
installation or Python dependencies at runtime.

To build from a checkout, install Lean 4.19.0 with `leanc`, Bash and a C
toolchain, then run `python3 -m pip install .` at the repository root.
The source build checks the Lean proofs. Use `python3 -m pip wheel .` to build
a wheel for another machine with the same OS, architecture and compatible C runtime.

## Format braced `.nfj` or read tab-indented `.nfjt`

The wheel also installs `nfj`. Use `nfj.format_nfj(source)` (or `nfj --fmt`)
to add explicit separators and align ordinary braced source. Each open brace
increases the depth by one and each open angle bracket decreases it by one.
Indentation is four spaces per positive depth. Parentheses and arrays do
not change depth. For a nested lookup write `<<m> "net"> "port"`.
Both the expression `if cond ( yes ) else ( no )` and block updates with
`if`, `else if` and `else` use the same underlying `If` primitive.

`nfj` selects [tab syntax](../native/TABS.md)
for filenames ending in `.nfjt` or with `--tabs`. From Python, translate
once and pass the ordinary source to any of the existing APIs.

```python
import newfoundjson as nfj

source = "INC :=\n\tλx\n\tx + 1\nINC\n\t41"
program = nfj.from_tabs(source)
assert nfj.evaluate(program) == 42
```

`from_tabs` checks syntax and preserves free global names such as `INPUT`
for a later call to `compile`. It raises `NewfoundJSONError` on a syntax
error. The published cost bounds concern the expanded source and exclude
layout translation.

## Certify a self-contained program

```python
import newfoundjson as nfj

loop = "(a:=2; for x in [3,4] (a=a*(x+1)+1); a)"
assert nfj.infer_depth(loop) == 1
assert nfj.evaluate(loop, max_depth=1) == 46
```

`infer_depth` finds the minimum depth accepted by the Lean generator without
evaluating the program. Its default search limit is 6. Set `max_depth` to
a nonnegative integer to change it. Zero is a valid limit.

`evaluate` checks depth **only when you supply a limit**. With a limit,
the Lean worker certifies and runs the same parse. It raises `Uncertified`
if it cannot find a certificate, including for the loop above with the
update changed to `a=a*a`. Certification can succeed for a program that
later raises `EvaluationError`, such as `1/0`.

The depth checker currently declines `Keys` and `Join`. Use ordinary
`nfj.evaluate` for these primitives, or the [schema
checker](../research/output-size/README.md#enumerating-keys-and-joining-strings)
to bound both work and output bytes on supported inputs.

```python
assert nfj.evaluate('<Join> ["/", <Keys> {"b":1,"a":2,"b":3}]') == "b/a"
```

Use `evaluate` for [global Flatten](../README.md#flatten). Both the
duplication-depth checker and the schema planner decline this form.
It can appear as a complete global definition or as the final result.

```python
assert nfj.evaluate("A := <Flatten> [[1,1],[],[2]]; A") == [1, 1, 2]
```

The installed command supports source files and inline expressions.

```sh
nfj-depth --infer -e '<<Fold> {[a,x]:a*(x+1)+1}> [2,[3,4]]'
nfj-depth -d 1 -e '<<Fold> {[a,x]:a*(x+1)+1}> [2,[3,4]]'
```

These print `1` and `46`. A fixed depth gives a polynomial bound in
source length under the [Lean cost model](../research/duplication-depth/native-transfer/).
It gives no specific time or memory quota. For a transformation with an
external `INPUT` and numeric quotas, use the schema API below.

## Check once and run many times

```python
import newfoundjson as nfj

rows = {"type": "array", "maxItems": 8,
        "items": {"type": "integer", "x-maxEncodedBytes": 3}}
program = "<<Map> {price: price + 1}> INPUT"
bounds = nfj.analyze(program, rows, max_output_bytes=50)
assert bounds.output_bytes == 56 and not bounds.admitted

with nfj.compile(program, rows, max_output_bytes=64, max_work=300) as plan:
    assert plan.bounds.work == 274
    assert plan.run([]) == []
    result = plan.measure([19, 49])
    assert result.value == [20, 50]
    assert result.raw == b"[20, 50]"
    assert (result.output_bytes, result.work) == (8, 74)
```

The schema uses the [bounded subset of JSON Schema](../research/output-size/README.md#input-contract).
The three bytes per integer include any minus sign. `INPUT` is a data binding.
Pass Python lists, dictionaries with string keys, strings, integers, finite
floats, booleans and `None`. Keep program source separate from input values.

| Function | Result |
| --- | --- |
| `nfj.evaluate(source)` | Decoded JSON for a trusted, self-contained native program. No quota checks. |
| `nfj.format_nfj(source)` | Formatted `.nfj` source with explicit step separators and four spaces per positive depth. |
| `nfj.infer_depth(source, max_depth=6)` | Minimum certified duplication depth within the limit. No evaluation. |
| `nfj.evaluate(source, max_depth=d)` | Decoded JSON after depth certification, or an exception. |
| `nfj.check_size(source, schema)` | Upper bound in compact UTF-8 bytes. Works for some programs with no work certificate. |
| `nfj.analyze(source, schema, **limits)` | `Bounds` with output and work bounds, formulas and separate admission decisions. |
| `nfj.compile(source, schema, **limits)` | Reusable `Plan` or an exception before any input is submitted. |
| `plan.run(data)` | Decoded JSON. |
| `plan.measure(data)` | `Receipt` containing native bytes and measured work. Use `.raw` to preserve the byte guarantee when forwarding. |

`max_output_bytes` and `max_work` are optional nonnegative integers, each
applied per input. Omitting a quota requests a bound without imposing a
limit. The optional `fuel=256` controls analysis depth. Charges are
[deterministic evaluator work units](../research/output-size/README.md#definition-of-a-work-unit).
Parsing, validation, serialization and analysis itself are outside the work
bound. A byte quota covers the exact native payload, excluding line framing.
Reserializing in Python can change the byte count.

Each plan holds one native process. Requests on one plan are serialized,
including across Python threads. Use a context manager or call `close()`.
Create a new plan inside each process when using multiprocessing.

## Keep matching rows

```python
import newfoundjson as nfj

rows = {"type": "array", "maxItems": 8,
        "items": {"type": "integer", "x-maxEncodedBytes": 3}}
with nfj.compile("<<Filter> {x: x <GT> 0}> INPUT", rows,
                 max_output_bytes=40, max_work=282) as plan:
    assert plan.run([3, 0, 3, -2, 4]) == [3, 3, 4]
    assert plan.measure([-10] * 8).work == 282
```

The [Filter bound](../research/output-size/README.md#filter) includes
the cost of testing items that are dropped. When a function parameter
returns JSON, [`{e}`](../README.md#callback-results) lets you return the
result directly. For example, `nfj.evaluate("AT1:={$f:{<$f> 1}}; <AT1> {n:n+1}")`
returns `2`.

## Add up a column

```python
import newfoundjson as nfj

rows = {"type": "array", "maxItems": 8,
        "items": {"type": "integer", "x-maxEncodedBytes": 3}}
total = "<<Fold> {[acc, x]: acc + x}> [0, INPUT]"
with nfj.compile(total, rows, max_output_bytes=19, max_work=356) as plan:
    assert plan.run([]) == 0
    assert plan.run([12, -3, 8]) == 17
```

[Fold](../README.md#fold) applies the callback to each pair of accumulator
and item, from left to right. You can bind `SUM := <Fold> {[a,x]: a+x};`
and reuse `<SUM> [0, xs]` inside a map, record or another fold.
The [checker](../research/output-size/README.md#bounded-left-fold) needs
bounded arrays of at most 4,096 items per fold and JSON accumulators.
It reports numeric bounds for the given schema. `nfj.evaluate` also
supports higher-order accumulators. The original whole-program syntax
`<Fold> [{acc: {x: acc + x}}, 0, INPUT]` still works in checked plans.

## Update several locals

`nfj.evaluate` and `nfj.compile` accept the same [block syntax](../README.md#local-updates).
With the `rows` schema above, the following plan keeps both a sum and a
count. Each request starts with fresh locals.

```python
summary = """(
  total := 0;
  count := 0;
  for x in INPUT (total = total+x; count = count+1);
  {"total": total, "count": count}
)"""
with nfj.compile(summary, rows) as plan:
    assert plan.run([12, -3, 8]) == {"total": 17, "count": 3}
    assert plan.run([]) == {"total": 0, "count": 0}
```

## Handling errors

- `BudgetExceeded` carries `.bounds`. Inspect `.bytes_admitted` and `.work_admitted` on those bounds to see which limit failed.
- `Uncertified` covers malformed programs, unsupported schemas and inconclusive analysis. It is the base class of `BudgetExceeded`.
- `InputError` reports a rejected request. `EvaluationError` covers language errors such as division by zero or a non-JSON result. Either leaves a checked plan usable.
- All four derive from `NewfoundJSONError`. A broken worker or missing executable raises a separate runtime or OS exception.

The Lean proofs cover the evaluator and resource analyses at their stated
syntax-tree boundaries. The Python wrapper, process transport and machine
code are outside the proofs. Set host limits for time, memory and ingress
size when serving untrusted requests. See the [proofs and 14 measured
examples](../research/output-size/README.md).
