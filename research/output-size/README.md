# Certify JSON payload size before deployment

The order export below attaches the order to each item. A two-item sample takes
166 bytes. The same program can exceed a 256 KiB budget when the order has 85
items. The checker finds the threshold without evaluating any order.

```text
ORDER = <INPUT> "order";
ITEMS = <INPUT> "items";
<<Map> {item: {"order": ORDER, "item": item}}> ITEMS
```

[Ten tight bounds](DEMOS.md) · [Four more examples](#arithmetic-dynamic-keys-and-recursive-merge) · [Lean theorem](GateSize.lean) · [Reproduction log](VERIFY.txt)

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
CLI appends one newline for framing. The quota covers the payload only.
Use `--jsonl FILE` for a batch sharing one plan. The Python wrapper buffers
the batch. Use `--json` for a machine-readable report including the formula,
parameters, suggestions and any decoded results. The report envelope and a
subsequent JSON re-encoding have their own sizes.

| Status | Meaning |
|---|---|
| 0 | An upper bound was obtained. Any supplied quota was met and any supplied inputs ran successfully. |
| 1 | The bound exceeds the quota. The checker withholds all payloads. |
| 2 | Invalid input, unsupported analysis, analysis depth exhausted or evaluation error. |

Omit `--limit` to compute a bound without enforcing a quota. A conservative
bound can exceed the attainable maximum, for example when `If` has a
constant condition. The checker considers both arms. A refusal alone does
not prove that an oversized output exists. Each of the original [ten examples](DEMOS.md) has a witness that attains its reported bound.

## Arithmetic, dynamic keys and recursive Merge

[The tenant gateway](examples/14-tenant-gateway/) combines all three rules.
It looks up the customer's tier, multiplies the seat count by that tier's
weight and overrides one nested setting.

```text
WEIGHTS = {"free": 1, "pro": 4, "business": 8, tier: 1};
BASE = {"limits": {"requests": 100, "burst": 5}, "audit": true};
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
literal and dynamic lookups, single-name `let`, lambdas and applications with
low or high binders. It supports direct `<<Map> f> xs` over bounded arrays,
nested maps, and `<If> [condition, yes, no]`. The condition need not be
analysable. Only its two possible output branches affect this bound.
An array of length at most n is analysed using one symbolic item.

The [sensor example](examples/07-sensors/transform.nfj) passes a formatter
as a higher-order argument and reuses the resulting closure. The tests
also cover Church iteration, shadowing and duplicate-key lookups.
The analysis can decline programs accepted by ordinary NewfoundJSON.
Examples include tuple binders, functions returned as output,
short-circuit `And` or `Or` as result expressions, and mapping a fixed
array literal. Unsupported result paths fail closed.
`--fuel` bounds the depth of symbolic evaluation, with a default of 256.
It gives no limit on the total amount of analysis work.

## Exactly what Lean proves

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
| [Primitives](Primitives.lean) | Native scalar and merge dispatch. |
| [Routing](Routing.lean) | Function dispatch, lookup fallbacks, preservation of array length by Map, and both paths through If. |
| [Analyse](Analyse.lean) | Sound symbolic evaluation and transfer to the native evaluator with cached globals. |
| [GateSize](GateSize.lean) | Executable validation, reusable plans and the admission theorem. |

The proof addresses output size. A certified program can still produce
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
byte for byte with the native CLI.
