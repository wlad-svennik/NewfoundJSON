# Certify execution cost and JSON payload size before deployment

The order export below attaches the order to each item. A two-item sample takes
166 bytes. The same program can exceed a 256 KiB budget when the order has 85
items. The checker finds the threshold without evaluating any order.

```text
ORDER := <INPUT> "order";
ITEMS := <INPUT> "items";
<<Map> {item: {"order": ORDER, "item": item}}> ITEMS
```

[Python API](../../newfoundjson/README.md) · [Filter](#filter) · [Bounded Fold](#bounded-left-fold) · [Execution cost](#execution-cost) · [14 work examples](WORK.md) · [Ten tight byte bounds](DEMOS.md) · [Four more examples](#arithmetic-dynamic-keys-and-recursive-merge) · [Lean theorem](GateSize.lean) · [Reproduction log](VERIFY.txt)

## Run the checker

Use Python 3.10 or later. From this directory, build once with Lean 4.19.0
and Bash. Skip the first command if you have the prebuilt executable.

```bash
./build.sh
python3 demo.py
python3 size.py examples/01-orders/transform.nfj examples/01-orders/schema.json --limit 262144
```

The last command exits with status 1. The [order schema](examples/01-orders/schema.json)
allows up to 100 items, 1,024 bytes per order and 2,048 bytes per item.

```text
Formula    max(2, (INPUT.items.maxItems * (INPUT.order.bytes + INPUT.items[].bytes + 23)))
  INPUT.items.maxItems = 100
  INPUT.order.bytes = 1,024
  INPUT.items[].bytes = 2,048
Upper bound    309,500 bytes
Output limit   262,144 bytes
LIMIT NOT CERTIFIED
Try INPUT.items.maxItems = 84 with other caps unchanged.
```

For a nonempty batch each record contributes up to 3,095 bytes. The braces,
keys, colons and spaces contribute 21 bytes. The array brackets and separators
add two bytes per record in total. Empty arrays cost two bytes. At 84 items
the maximum is 259,980 bytes. At 85 it is 263,075. The test suite checks
both endpoints with actual requests.

To run a certified payment export on an external JSON value, use

```bash
d=examples/02-payments
python3 size.py "$d/transform.nfj" "$d/schema.json" --limit 256 --input "$d/input.json"
```

With input, the compact payload goes to stdout and the report to stderr. The
CLI appends one newline for framing. The byte quota covers the payload only.
Use `--jsonl FILE` for a batch sharing one plan. The Python wrapper buffers
the batch. Use `--json` for a machine-readable report including the formula,
parameters, suggestions and any decoded results. The report envelope and a
subsequent JSON re-encoding have their own sizes.

| Status | Meaning |
|---|---|
| 0 | Bounds were obtained. Any supplied quotas were met and any supplied inputs ran successfully. |
| 1 | At least one bound exceeds its quota. The checker withholds all payloads. |
| 2 | Invalid input, unsupported analysis, analysis depth exhausted or evaluation error. |

Omit `--limit` to compute a byte bound without enforcing a byte quota. A conservative
bound can exceed the attainable maximum, for example when `If` has a
constant condition. The checker considers both arms. A refusal alone does
not prove that an oversized output exists. Each of the original [ten examples](DEMOS.md) has a witness that attains its reported bound.

## Execution cost

The same schema can give two programs the same output quota and very
different execution costs. For example, the [stock export](examples/04-stock/)
looks up the warehouse inside a callback. Its linked body includes all
of `INPUT`. Substitution visits that body once per row, then evaluation
visits the referenced value again. The [cached version](examples/04-stock/cached.nfj)
looks up the warehouse once and refers to the resulting string.

| Program | Work formula for at most n rows | Bound at 120 rows | Byte bound |
|---|---:|---:|---:|
| Original | 18n² + 103n + 27 | 271,587 | 13,440 |
| Cached warehouse | 95n + 39 | 11,439 | 13,440 |

Try a 12,000-unit quota. The first command refuses the contract before
evaluating a request. The second admits the full batch size and executes
the sample in 229 units.

```bash
d=examples/04-stock
python3 size.py "$d/transform.nfj" "$d/schema.json" --work-limit 12000
python3 size.py "$d/cached.nfj" "$d/schema.json" --work-limit 12000 --input "$d/input.json"
```

Use `--work` to infer a formula without imposing a work quota. Combine
`--work-limit` and `--limit` to enforce both constraints. Each limit applies
per input. With `--jsonl`, one analysis covers all the records. The
`--json` report includes the unsimplified formula, bound, separate admission
decisions and a list of measured charges. Ordinary byte-only plans use the original
interpreter. The legacy three-element Fold form always uses its checked loop.

```python
from size import check

rows = {"type": "array", "maxItems": 4,
        "items": {"type": "integer", "x-maxEncodedBytes": 3}}
report, payloads = check("<<Map> {x:x}> INPUT", rows,
                         work_limit=58, inputs=[[], [12], [1, 2, 3, 4]])
assert report["workBound"] == 58
assert report["actualWork"] == [10, 22, 58]
```

For this example the formula is 12n + 10. The input and its reference
cost 1 + 2n and 2 + 2n. Map setup and the output terminator contribute
seven units. Each iteration adds one list cell and a seven-unit callback.
The checker analyses a single symbolic element, even for a very large n.

### Definition of a work unit

[Meter.lean](Meter.lean) defines the executable accounting rules. The
meter runs on concrete linked syntax. It receives neither the work
estimate nor the work limit. These deterministic charges are a policy
for comparing and limiting evaluations. They do not measure processor
instructions, elapsed time or peak memory.

| Event | Units |
|---|---|
| Visit an expression, including a named reference | 1, plus the visits to evaluated children |
| Prepare a call after evaluating the function | 1, even if evaluation of the argument fails |
| Bind a lambda argument or execute a fallback | Node count of the linked body plus node count of the argument, then evaluation of the substituted body |
| Look up an object key | One additional unit per top-level field, including shadowed entries |
| Scalar primitive, including comparison | Compact byte count of its argument, including array framing for a binary primitive |
| Keys | Compact byte count of the input object, including shadowed fields |
| Join | Compact byte count of the two arguments as an array, plus the quoted separator width for each element in the parts array |
| Recursive Merge | Square of the node count of its two-element argument array |
| Map | One unit per visited entry and one for the final terminator on completion, plus each callback application |
| Filter | The same predicate traversal as Map, then one unit per entry for applying the Boolean mask |
| Fold | Two units per item plus binding and evaluating the step body, and one for the terminator on completion |
| If | Evaluate the guard and just the selected arm, after call setup |

A scalar, list terminator or variable is one node. Each array or field
cell adds one node to its two children. An object, reference or lambda
adds one to its child. A call adds one to its function and argument.
A program pays for the input, every evaluated global definition and the
final expression. Visiting a lambda alone costs one. Binding it can
therefore cost much more. A failed subexpression stops the remaining
evaluation and retains all charges incurred so far.

The static analysis adds sequential costs, takes the maximum of the two
possible branch costs after paying for the guard, and multiplies the
callback bound by the array cap. It also allows for misses on fallback
tables. For opaque subtrees with b encoded bytes, [cap_nodes](Footprint.lean)
gives a conservative bound of 2b + 1 nodes. A long string and a collection
of many small items can have similar byte counts. This explains much of
the slack in the order, payment and consent examples.

The cost of a primitive is its stated charge. The model does not bound
the internal CPU work of big-integer arithmetic, equality, key comparison
or recursive merging by that number of machine operations. Parsing, linking,
validation, static analysis, transport, rendering and the accounting
overhead itself are outside the evaluation charge. Keep independent
resource controls for untrusted input.

### Soundness of the cost analysis

- [work_sound](ExecutionCost.lean) proves the estimate for every input
  matching the schema and every evaluation depth at least as large as
  the successful analysis depth. It covers both errors and successful
  results and rules out exhaustion of the depth parameter.
- [native_work](NativeWork.lean) proves that whenever the original
  `Native.run` succeeds on such an input, the meter returns exactly
  the same value within the predicted cost.
- [run_hit](MeterTrace.lean) constructs a derivation in the original
  named evaluation semantics for each successful metered run.
- [Plan.admitted and Plan.both](WorkPlan.lean) connect the numerical
  quota checks to the actual guarded API. Invalid inputs are refused
  before evaluation. Every successful admitted response fits both limits.

Work certification can decline programs accepted by the byte checker.
For instance, the byte checker can ignore an opaque `If` condition. Work
certification requires an analysable data result for the guard. Both
branches must be analysable even when the condition is a constant.
A refused contract can still have cheap individual inputs. Tightening a
schema calls for running the checker on the new contract.

See [all fourteen work formulas and measurements](WORK.md). Run
`python3 work_demo.py` to regenerate the table, or add `--compare-native`
after building the ordinary interpreter.

## Filter

For `<<Filter> p> INPUT` the byte checker reuses the input array's
maximum length and item shape. Any successful result is a sublist, so
this bound holds even if the predicate is opaque. The work checker
also needs a bound for testing an arbitrary item. It charges the full
predicate traversal and then the selection pass. If evaluating a
predicate fails, execution stops at that call. A non-Boolean result
is reported when the mask is applied.

For eight integers of at most three encoded bytes each, the following
program has bounds of **40 bytes and 282 work units**.

```text
<<Filter> {x: x <GT> 0}> INPUT
```

Eight copies of `123` attain both bounds. Eight copies of `-10` take the
same work and return `[]`, just two bytes. [API tests](test_api.py)
check both cases and their quota thresholds.

[Routing.lean](Routing.lean) proves the sublist size rule. The
[work proof](Combinators.lean) reuses the callback bound from `Map`.
[ReplayControl.lean](ReplayControl.lean) relates a successful native
run to the same Boolean mask in the meter. The checker recognises the
direct curried form. Higher-order uses may fall outside its fragment.
`{e}` is analysed through its actual generated binding and lookup, so
both are charged.

## Bounded left fold

The [invoice summary](examples/11-line-totals/summary.nfj) defines a
reusable reducer and calls it inside an object. Each callback gets the
running total and the next line together as a pair.

```text
TOTAL := <Fold> {[total, line]:
  total + ((<line> "units") * (<line> "unitCents") - (<line> "discountCents"))
};
{"currency": "GBP", "totalCents": <TOTAL> [0, INPUT]}
```

```bash
d=examples/11-line-totals
python3 size.py "$d/summary.nfj" "$d/schema.json" --limit 256 --work-limit 30000 --input "$d/input.json"
```

The two lines contribute 1,688 and 5,000 cents. The result is
`{"currency": "GBP", "totalCents": 6688}` in 349 work units. The
100-line contract allows at most 247 bytes and 29,113 units.

### What is supported

The built-in `<<Fold> step> [seed, items]` can occur inside other
expressions. It returns the seed on empty input and stops at the first
error. The checker can handle computed seeds and arrays, captured
variables, partial applications, and folds inside maps and other folds.
For example, this sums a matrix with bounded row count and row length.

```text
<<Fold> {[total, row]: <<Fold> {[a, x]: a + x}> [total, row]}> [0, INPUT]
```

You can also use [local updates](../../README.md#local-updates).
The parser carries the written variables as one state through `Fold`.

```text
(
  total := 0;
  count := 0;
  for x in INPUT (total = total+x; count = count+1);
  {"total":total, "count":count}
)
```

The checker follows nested tuple patterns when it knows the component
shapes. [`unpack_ok`](FoldShape.lean) justifies substituting those data
components sequentially. The checker must establish JSON data shapes
for the seed, items and accumulator at every step. The [ordinary interpreter](../../README.md#fold) also supports
higher-order accumulators and other callable values.

### How the bounds are calculated

A finite accumulator can grow exponentially. Starting at `0`,
the update `[acc, acc]` takes a payload of b bytes to 2b + 4 bytes. After
eight iterations the result occupies 1,276 bytes. A 1,275-byte quota
refuses that program before the first request.

1. Infer the seed shape, item shape and maximum length of the array.
2. At each possible position, analyse the callback on the current
   accumulator and one abstract item. Record the result size and cost.
   Keep the outer tuple and summarise each component separately. An
   integer keeps its numeric bound and a nested composite becomes a byte
   cap. This prevents repeated copying of a whole symbolic subtree.
3. Bound the result over **all** prefixes including the empty one.
   A step can shrink its input. Charge two units per iteration for the
   list cell and call, plus binding and evaluating the body. Completion
   costs one unit for the terminator. Evaluating the original expressions,
   including the seed and array, incurs the usual charges.

Plans using Fold report numeric bounds at the specified schema limits.
The planner checks up to 4,096 positions per fold and refuses a step
whose byte bound or body charge reaches 2²⁵⁶. Nested folds can multiply
the amount of planning work. The quotas apply to execution, so hosts
should limit analysis resources separately.

[FoldShape.lean](FoldShape.lean) defines the scan and proves in
`Fold.chain_iff` that the left-to-right loop agrees with the expansion
in the native semantics. [FoldLogic.lean](FoldLogic.lean) proves the
result bound. [CallBudget.lean](CallBudget.lean) proves the work bound
including errors, and [Replay.lean](Replay.lean) recovers successful
native executions in the meter. These results feed the ordinary
[plan theorems](NativeWork.lean).

The original [invoice](examples/11-line-totals/invoice.nfj) uses
`<Fold> [{acc: {item: body}}, seed, INPUT]`. This whole-program
shorthand for a closed step and literal seed retains its original
[checked loop and accounting](Fold.lean). Existing user globals named
`Fold` still take precedence after their definition.

## Arithmetic, dynamic keys and recursive Merge

[The tenant gateway](examples/14-tenant-gateway/) combines all three rules.
It looks up the customer's tier, multiplies the seat count by that tier's
weight and overrides one nested setting.

```text
WEIGHTS := {"free": 1, "pro": 4, "business": 8, tier: 1};
BASE := {"limits": {"requests": 100, "burst": 5}, "audit": true};
BASE <Merge> {
  "limits": {"requests": (<INPUT> "seats") * (<WEIGHTS> <INPUT> "tier")}
}
```

For 27 business seats the output is 56 bytes.

```json
{"limits": {"requests": 216, "burst": 5}, "audit": true}
```

The seat count takes at most four bytes. Every weight, including the
fallback, is a one-digit integer. Allowing one byte for a sign gives
six bytes for the product. The remaining JSON costs 53 bytes. The checker
can therefore certify a **59-byte** quota before receiving a request.

```bash
d=examples/14-tenant-gateway
python3 size.py "$d/transform.nfj" "$d/schema.json" --limit 59 --input "$d/input.json"
```

These four regression examples use conservative upper bounds. The sample
column measures the supplied input's output in bytes.

| Transformation | Sample | Bound | What determines the bound |
|---|---:|---:|---|
| [Invoice line totals](examples/11-line-totals/) | 72 | 5,300 | At most 100 rows, each with a product and a discount. |
| [Region routing](examples/12-region-routing/) | 42 | 136 | Eight lookups, each of which can take the 15-byte fallback. |
| [Service overlay](examples/13-service-overlay/) | 105 | 201 | Nested TLS fields survive and the supplied host list replaces the old list. |
| [Tenant gateway](examples/14-tenant-gateway/) | 56 | 59 | The integer property survives a dynamic lookup and fallback. |

### Numeric rules

For operand byte bounds x and y, let a = max(1, x) and b = max(1, y).
The checker treats those widths as conservative bounds on digit counts.
Each integer rule allows a sign. Addition and subtraction also allow a carry.

| Operation | Byte bound |
|---|---|
| Integer negation | a + 1 |
| Integer addition or subtraction | max(a, b) + 2 |
| Integer multiplication | a + b + 1 |
| Division | 26 |
| Numeric comparisons, equality, inequality, `Not` | 5 |

When the operands might be floating point, negation, addition, subtraction
and multiplication take the maximum of the integer rule and 26. Division
always uses the floating-point rule. [FP.rendered](FloatSize.lean) proves
the 26-byte ceiling for the native formatter after successful binary
rounding, including a possible sign, decimal point and exponent. This
ceiling does not apply to arbitrary integer literals. The input validator
checks the integer tag before relying on an integer-only rule.

### Keys chosen at runtime

A literal key in a closed record selects the last matching field. A key
computed from input takes the maximum encoded width among candidate fields.
This includes shadowed entries. A table with a single-name fallback also
includes the width of the fallback applied to the symbolic argument.
The result retains its integer guarantee if every alternative has it.
A lookup inside an opaque subtree can use the cap of that entire subtree.

A missing key without a fallback can still cause an evaluation error. The
language requires literal names in object constructors. Dynamic keys here
refer to lookup expressions such as `<ROUTES> region`.

### Enumerating keys and joining strings

`<Keys> INPUT` returns distinct field names in first-insertion order. A
closed input record follows the order in its schema. The key array fits
within the object's byte bound because each name keeps the same JSON
escaping and removing duplicates can only shrink the result. The checker
retains the byte cap without an array shape, so it can pass the result to
`Join` but cannot yet certify `Map` over it. A table with a function
fallback is outside this rule.

For `<Join> [separator, parts]`, the checker adds the array's byte bound
to the quoted separator width times the maximum number of elements. This
allows one separator per element even though the evaluator only inserts
separators between elements. The rule covers quotes, backslashes and
Unicode escapes, as proved in [KeyJoin.lean](KeyJoin.lean).

```python
from size import check

strings = {"type": "array", "maxItems": 3,
           "items": {"type": "string", "x-maxEncodedBytes": 8}}
report, out = check('<Join> ["/", INPUT]', strings, limit=39,
                    work_limit=68, inputs=[[], ["a", "b"]])
assert report["bound"] == 39
assert report["workBound"] == 68
assert out == [b'""', b'"a/b"']
```

The array needs at most 30 bytes including punctuation. The checker adds
three copies of the three-byte separator. It can also bound
`<Join> ["/", <Keys> INPUT]` using the object cap to estimate the number
of keys. The checker must see the two argument positions separately. It
declines `<Join> INPUT` when the schema only gives a byte cap for the
whole pair. User-defined globals named `Keys` or `Join` use their own bodies.

### Recursive overlays

For two known plain records, [mergeShape](MergeShape.lean) mirrors the
native dictionary operations. Duplicate base keys retain the first position
and the last value. Overlay fields are processed in order. A collision
between two objects recurses. Other known collisions take the right value,
including array replacements. The resulting field shapes can be used in
later lookups and arithmetic.

[Overlay.nested_safe](MergeCost.lean) proves for every native recursion
index that the compact byte count of the result is at most the sum of
the two input sizes. This also covers duplicate keys and escaped names.
When the structure is unknown, the checker can use this sum for the entire
collision. It does the same after 128 levels of structural analysis. This
cutoff controls precision only. The native merge still runs to its full
depth. The rules apply to plain data objects. Tables with function
fallbacks are supported for lookup and excluded as merge operands.

## Input contract

The external global `INPUT` is bound directly to data. A program cannot
redefine it. The Python interface accepts a small subset of JSON Schema
plus one extension. It rejects unknown keywords. All examples include
a complete input schema.

| Form | Constraints |
|---|---|
| Record | `type: object`, `properties`, all keys listed once in `required`, and `additionalProperties: false`. Keys are ordered according to the schema before execution. |
| Repeated data | `type: array` with one `items` schema and a nonnegative `maxItems`. |
| Bounded subtree | `x-maxEncodedBytes` limits the whole value under the native compact renderer, including quotes and escapes. An optional primitive, array or object type is checked by the host. Projection can use the entire subtree cap. |
| String | `type: string` with `maxLength` uses a conservative cap of `2 + 12 * maxLength`. Use `x-maxEncodedBytes` instead for a tighter wire contract. |
| Boolean or null | A plain type gives a cap of five or four bytes respectively. |

Use a decimal byte cap for numbers. The host distinguishes integer and
floating JSON representations, rejects duplicate input keys and uses its
standard JSON number parser. Limits are checked against the actual
native representation after input decoding. In particular, the byte count
of an unescaped UTF-8 source file can be smaller than the encoded JSON.
A field named `💡` uses two Unicode escapes in the native output.

## Supported transformations

The symbolic evaluator handles literal data, arrays, records, globals,
literal and dynamic lookups, local `:=` bindings and `=` updates, lambdas and applications with
low or high binders. It supports direct `<<Map> f> xs` and `<<Filter> p> xs` over bounded arrays,
nested maps, [bounded folds](#bounded-left-fold), short-circuit `<And>` and `<Or>`, and `<If> [condition, yes, no]` (including `if` / `else` expressions and block update steps). The condition need not be
analysable for byte-only plans. Only its two possible output branches affect the byte bound.
An array of length at most n is analysed using one symbolic item.

When the final expression is an `If`, the checker takes the larger of the
two complete output bounds. For example, `<If> [INPUT, [1000, 0], [0, 1000]]`
needs nine bytes for either Boolean input. For intermediate tuples the
checker bounds each position separately so a later binding can unpack it.

The [sensor example](examples/07-sensors/transform.nfj) passes a formatter
as a higher-order argument and reuses the resulting closure. The tests
also cover Church iteration, shadowing and duplicate-key lookups.
The analysis can decline programs accepted by ordinary NewfoundJSON.
Examples include [global Flatten](../../README.md#flatten), general
higher-order tuple binders outside data unpacking, functions returned as
output and mapping a fixed array literal. The planner rejects `Flatten`
even in an unused definition because globals are evaluated eagerly.
Unsupported result paths fail closed.
`--fuel` bounds the depth of symbolic evaluation, with a default of 256.
It gives no limit on the total amount of analysis work.

## Output-size proof

[Wire.infer_sound](Analyse.lean) quantifies over all future inputs fitting the
schema. For every successful evaluation by the original `Native.run` on that
input and program, the result is pure data and the UTF-8 size of its compact
`Native.render` string is at most the inferred bound.

[Wire.Plan.admitted](GateSize.lean) is the API guarantee. If a plan passes
the quota check, **every payload it returns fits the quota**.

```lean
theorem Plan.admitted {p : Plan} {input output limit} (ok : p.admit limit = true)
    (r : p.run input = .ok output) : output.utf8ByteSize ≤ limit
```

There is no input-validity hypothesis here. [The validator](GateSize.lean)
rejects values that violate the recorded structural and byte limits.
The plan stores the original syntax, schema and bound together with a proof
of successful inference. The proof disappears on compilation. The runner
never needs to render and measure a candidate output to justify admission.

| Module | Proof obligation |
|---|---|
| [Wire](Wire.lean) | Exact compact byte count for the native renderer, including key and value escaping. |
| [Bounds](Bounds.lean) | A value matching a shape fits its formula. The only formula operations are addition, multiplication and maximum. |
| [Symbolic](Symbolic.lean) | Symbolic source construction, substitution under binders, and last-key-wins projection. |
| [Scale](Scale.lean), [FormatSize](FormatSize.lean), [FloatSize](FloatSize.lean) | Decimal exponent range, formatting and a concrete bound for the native floating-point renderer. |
| [Arithmetic](Arithmetic.lean) | Integer digit growth, floating-point results, division and comparisons. |
| [Lookup](Lookup.lean) | Literal and computed keys, including opaque data and integer-only lookup tables. |
| [MergeCost](MergeCost.lean), [MergeShape](MergeShape.lean) | Additive bound and field-by-field simulation of recursive overlays. |
| [KeyJoin](KeyJoin.lean) | Distinct key arrays and the escaped byte count of joined strings. |
| [Primitives](Primitives.lean) | Native scalar, key enumeration, string joining and merge dispatch. |
| [Routing](Routing.lean) | Function dispatch, lookup fallbacks, preservation of array length by Map, sublists from Filter, and both paths through If. |
| [Analyse](Analyse.lean) | Sound symbolic evaluation and transfer to the native evaluator with cached globals. |
| [GateSize](GateSize.lean) | Executable validation, reusable plans and the admission theorem. |

This theorem addresses output size. A certified program can still produce
a language error. It gives no CPU, stack, heap, time or isolation guarantee.
The Python schema translation, host type validation, formula display,
suggestions, transport, compiler and machine code are outside the proof.
The enforced byte cap comes from Lean. The host suggests smaller array
limits by varying one parameter at a time. Check a revised contract again
before relying on a suggestion.

## Reproduce the results

```bash
./verify.sh
```

The build uses the upstream native sources and removes the old command-line
entry point for linking. It also reuses three arithmetic modules from
[the native transfer proofs](../duplication-depth/native-transfer/). The
build drops an unused import of the generated DepthSize module in its local
copy of Decimal. The upstream source files stay unchanged. Verification also rechecks the proofs against the
original untrimmed Main module with kernel trust level zero and warnings as
errors. The demo compares normal and worst-case requests with the unmodified
native executable, verifies the exact quota and one byte below it, and checks
the examples in [DEMOS.md](DEMOS.md) for drift. The test suite covers malformed
requests, Unicode escapes, empty batches, nested values, higher-order programs,
invalid schemas, conservative refusal, 200 deterministic random arrays and
200 random recursive overlays. The [extension tests](test_extensions.py)
compare the four additional examples and numeric and lookup boundary cases
byte for byte with the native CLI. The [work tests](test_work.py) also
cover early errors, lazy branches, higher-order substitution, combined
quotas, exact formulas, the stock rewrite and 200 random mapped arrays.
The [Python API tests](test_api.py) cover all fourteen examples, session reuse,
concurrent calls, error recovery and bounded folds. The verification script runs both sets of demonstrations, checks both
generated reports for drift and compares stress tests with the native CLI.
