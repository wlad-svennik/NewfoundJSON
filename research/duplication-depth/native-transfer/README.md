# Polynomial bounds for the native evaluator

[Carry.checked_program](Complete.lean) connects a duplication-depth certificate to the result of the ordinary Lean interpreter. For every request that passes the checks, the checked runner gives exactly the value or error of `Native.evalText` on the submitted text. At fixed depth the following quantities are polynomial in the UTF-8 length of that text.

- The number of evaluator entries and strict function dispatches combined.
- The size of each recorded term, including the strings it stores, and the size of the final value.
- The total charge for visiting those terms, including a model that accounts for the bit widths of arithmetic operands and intermediate products.
- The UTF-8 length of the compact or pretty rendering of any successful value.

A failed evaluation pays for its prefix through the failing operation. The theorem concerns evaluation under the explicit charges below. [The front-end proof](FRONTEND.md) bounds parsing, matching and checking in the combined size of source and decoded certificate. It covers rejected proposals too. [Carry.Front.combined_bound](WholeCost.lean) combines these charges with evaluation and rendering at fixed depth. [The Lean certificate generator](GENERATION.md) removes the certificate-size parameter for its own proposals. [Carry.Gen.source_polynomial](SourceTime.lean) combines generation, checking, evaluation and rendering into one polynomial in source length at fixed depth, including rejections. Parsing takes linear work apart from exact conversion of decimal floating-point literals. The separate finitary and stratification checks, transport and compiled runtime costs remain outside these bounds.

[Carry.Work.primitive_transfer](PolynomialWork.lean) goes further. For each fixed depth, Lean constructs a single polynomial in parsed program size that bounds [the work of the individual algorithms](PRIMITIVES.md). These include binary arithmetic, decimal conversion, substitution, merging, sorting and dictionary operations. The compiled interpreter keeps its existing runtime primitives. [Carry.Work.degree_bound](DegreeWork.lean) gives a combined upper bound of $K_d(p+1)^{69+28d}$ for evaluation and rendering, with $p$ the parsed size. The exponent is deliberately loose.

## Run it

Use Lean 4.19.0 and Python 3.10 or later. From the repository root run

```sh
cd research/duplication-depth
bash native-transfer/verify.sh --keep
python3 native-transfer/checked.py --lean examples/four.nfj
python3 native-transfer/checked.py -d 3 examples/four.nfj
python3 native-transfer/checked.py -d 2 -e '<<Map> {x:x+1}> [1,2,3]'
```

The optional `-d N` flag sets the maximum duplication depth for a single program. Both the wrapper and the compiled checker default to 6. The two runs of `four.nfj` both return `4`. The last command returns `[2, 3, 4]`. At depth 2 the first program fails certification. The `--lean` flag selects [compiled incremental inference](INCREMENTAL.md). Lean proves that it produces exactly the same requests and results as the reference generator. The default Python producer also uses the compiled verifier. A missing certificate, malformed request or incompatible tree stops execution. An accepted program can still give a language error such as division by zero. Both kinds of failure have nonzero exit status.

The build always starts in a fresh directory. The `--keep` option saves the resulting Lean modules and the compiled `.build/nfj-depth` executable. Use `--check-stream` on that executable to certify multiple programs in one process. Rebuild after changing the sources. The runner reads a file or standard input as UTF-8 without converting line endings. It can also take an expression with `-e`.

To run the paid-orders filter with the compiled checker, use the following commands from the same directory.

```sh
native-transfer/.build/nfj-depth --infer ../../examples/paid.nfj
native-transfer/.build/nfj-depth -d 1 ../../examples/paid.nfj
```

The first prints `1`. The second returns orders 17 and 23. [The filter proof](MapEval.lean) accounts for the predicate calls and uses the native selection proof to bound the survivors at their new positions.

The [subtotals example](../../../examples/subtotals.nfj) reuses a partially applied fold inside a map and again on the resulting array.

```sh
native-transfer/.build/nfj-depth --infer ../../examples/subtotals.nfj
native-transfer/.build/nfj-depth -d 4 ../../examples/subtotals.nfj
```

These print `4` and `{"subtotals": [200, 0, 60], "total": 260}`. [FoldEval](FoldEval.lean) proves that the native loop can pay for all its turns while transferring the accumulator once per turn. See the [copy rules and worked examples](../README.md#fold).

## Why the certificate applies to this program

Consider `let x=3*3 in (x*x)*x`. The last multiplication receives `81` and `9`. A count of syntax nodes alone cannot distinguish those operands from integers with thousands of digits.

1. Either [Lean](FastPath.lean) or [Python](checked.py) proposes a named checker tree, a key table and evidence. The request also contains the original text. The gate checks proposals from either producer.
2. [Lean](Gate.lean) parses the text with the native parser. [The matcher](Relate.lean) constructs a proof of [alignment](Transfer.lean) with that particular tree. It checks binding, patterns, code sites, applications, collections, object fallbacks and the correspondence between cached definitions and outer lets. It also checks two size limits and runs the existing Boolean depth checker.
3. The checked path performs the same finitary and stratification checks as the ordinary interpreter and calls `Native.run` on that same parse. [The replay theorem](Request.lean) starts with the decoded request. It requires no parser agreement assumption.
4. [The instrumented engine](Clock.lean) records each argument to `evaluate` and each evaluated pair `.ap g u` passed to strict dispatch. The example therefore records `81 * 9`, even though the original source never contains `81`. The build regenerates this engine from [the original](../../../native/Engine.lean) with [instrument.py](instrument.py) and compares it byte for byte. [Lean proves](NativeBound.lean) that erasing the trace preserves every result and error, even without a certificate.

The checker abstracts literals and groups certain primitives into classes. For example, a proposal for the scalar `1` can cover the scalar `7`. In that case the evaluator reads `7` from the native tree and returns `7`. The certificate concerns resource usage. It does not authenticate a particular source file. The two parsers may still disagree on other inputs. Both lexers now end comments at CR, LF or CRLF.

## The bounds

For the general parsed-program theorem [Carry.native_bytes](Payload.lean), let $n$ be the size of the checker tree plus the maximum UTF-8 token length in the native tree. The hypotheses are `Aligned ds x e` and `Depth.check e d ev = true`. No trace, successful execution or cost estimate is supplied by the caller.

For the executable theorem, let $m$ be either the UTF-8 length of the source or [the size of the native parse](SizeLimit.lean), including the definitions. The gate checks $n\le 8(m+1)$ for each measure. By monotonicity, every bound below holds with $n=8(m+1)$, independently of the size of the evidence. These conservative checks can reject a proposal.

At depth $d$ put

$$
N=4n^2+2,\quad B=N(N+1)(2N+1)^d,\quad
S=(6n+12)(B+1),\quad C=SB+8B.
$$

There are at most $C$ events. Each recorded tree and the final value have at most $S$ nodes. The count includes unopened bodies, patterns, field spines and cached references. It unfolds shared pointers.

Let $F$ be the fixed bound on the output length of the native float formatter after rounding. [FloatRange](FloatRange.lean) proves that its possible inputs form a finite set. The proof uses existence of a maximum and never computes it. Put

$$
W=(S+F+10)(S+1)+1,\qquad D=S+2SW.
$$

Each token has at most $W$ UTF-8 bytes. For a term $u$, write $b(u)$ for one unit per node plus the UTF-8 bytes of all its stored strings. [Payload](Payload.lean) proves $b(u)\le D$. For any fixed natural $k$ the sum over events and the successful result satisfies

$$
\sum_u (n+b(u)+1)^k \le (C+1)(n+D+1)^k.
$$

### Additive updates

In `[a,b] := [b,a+b]`, a copy of `b` goes into a sum. The number can
grow with each turn even when the structural depth stays fixed.
[Growth](Growth.lean) shows that a sum or difference needs at most one
more decimal digit than its wider operand. Allowing one additional byte
for a sign gives a bound of two extra bytes per strict dispatch.

[The gate](Gate.lean) checks [every definition and the final expression](Tokens.lean)
for multiplication. Only a multiplication-free parse may match `+` or `-`
to a fresh scalar call. In this case the structural proof bounds tree nodes
and visits. A second argument bounds token widths.

- [AdditiveData](AdditiveData.lean) proves that substitution, tuple binding and recursive merge preserve the width bound and cannot introduce multiplication.
- [AdditiveEval](AdditiveEval.lean) accumulates the allowance over the instrumented evaluator's trace, including failure prefixes.
- [AdditiveCalls](AdditiveCalls.lean) covers primitive calls, callbacks, the evolving accumulator, and lazy branches that have no strict dispatch.
- [AdditiveRun](AdditiveRun.lean) proves the invariant through evaluation and the global cache.

[Carry.additive_bound](Transfer.lean) gives at most $n+F+6+2v$ bytes per token in
the recorded terms and final result, where $v$ is the actual number of events.
`widthRoom` proves this fits $W$ whenever $v\le C$. The same polynomial bounds
therefore apply in both cases. The integration tests change an addition to
multiplication and separately change a division in an unrelated global to
multiplication. Both changes invalidate the proposed additive certificate.

### General arithmetic

[Decimal](Decimal.lean) proves bounds for the native decimal reader and integer printer. [Growth](Growth.lean) proves that the sum of the two digit allowances covers addition, subtraction and multiplication. Each duplicated value takes its allowance with it. [Clone](Clone.lean) pays for copying, [Beta](Beta.lean) handles substitution, and [MapEval](MapEval.lean) accounts for callbacks. [Evaluator](Evaluator.lean) proves the invariant by induction on the native call relation. [Top](Top.lean) extends it to the global cache.

[Widths](Widths.lean) bounds decoded integers and rounded rational operands. [BitMeter](BitMeter.lean) reserves $r(u)$ bits for a unary operand or twice the sum of both operand widths for binary operations. It considers both exact and mixed rounding paths. The reserve covers the cross products, sums, differences and denominators listed in `intermediate`. Lean proves

$$
\sum_u (1+b(u)+r(u))^3 \le (C+1)(12289+9D)^3.
$$

The cubic charge is a measure of operand widths. [The separate algorithmic bound](PRIMITIVES.md) counts recursive operations and binary digit steps. [Print](Print.lean) separately proves that the actual renderer emits at most $(48+4D)D$ UTF-8 bytes, including [Unicode escapes and indentation](Escapes.lean). [PrintedWork](PrintedWork.lean) bounds the work of a renderer that charges for copying both arguments of every concatenation and proves that it produces the same output as the native printer.

## Checks

[Instances](Instances.lean) instantiates the general theorem with the two existing kernel-checked certificates. Totals include the result once. Events include both evaluator entries and strict dispatches.

| Example | Depth | Result | Events | Total nodes | Total $b(u)$ |
|---|---:|---|---:|---:|---:|
| `<TWICE> TWICE` applied to increment and zero | 3 | `4` | 72 | 951 | 1922 |
| Nested `Map` | 2 | `[[2, 3], [4, 5]]` | 84 | 631 | 1388 |

[PrimitiveTests](PrimitiveTests.lean) checks arithmetic on 1,024 input pairs, decimal and rounding cases, repeated keys, nested merges, binding and string comparisons. [The executable tests](check_gate.py) compare accepted runs with the Python reference and exercise malformed proposals, changed syntax, an inflated annotation, non-BMP Unicode, a long string, large integers and runtime errors. [RenderTests](RenderTests.lean) compares both layouts on 16 values. The separate [comment regression](comments.py) checks that a chain of duplications inside a dormant function stays dormant. [VERIFY.txt](VERIFY.txt) records the checks.

To include both ordinary interpreters and the stand-alone checker, run from the repository root

```sh
bash native/build.sh
python3 native/check.py
bash research/duplication-depth/verify.sh
python3 research/duplication-depth/native-transfer/comments.py
```
