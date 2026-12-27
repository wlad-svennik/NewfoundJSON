# NewfoundJSON · Duplication depth in Lean

The [NewfoundJSON Python package](../../newfoundjson/README.md#certify-a-self-contained-program)
includes the compiled Lean checker as `nfj-depth`. Use `nfj.infer_depth(source)`
for inference and `nfj.evaluate(source, max_depth=d)` for checked execution.
The ordinary interpreters impose no depth limit. The Lean theorem
[Depth.certified_sound](Certified.lean) guarantees termination and a bound
on duplication for every accepted program. At fixed depth, the number of
reduction steps and the sizes of intermediate values are polynomial in
the input size, even for computations that end in an error.

The checker declines [global Flatten](../../README.md#flatten).
The [alignment proof](native-transfer/NativeBound.lean) shows that
every aligned program uses the ordinary evaluator on the checked path.
The separate [span and arity bounds](../level-span/#global-flatten)
cover programs that use the new rule.

The [native transfer theorem](native-transfer/) extends the bound to the
Lean evaluator. The [checked runner](native-transfer/checked.py) validates
the certificate against Lean’s own parse and runs that same tree.
[The primitive cost proof](native-transfer/PRIMITIVES.md) gives a uniform
polynomial in parsed size at fixed depth. It includes cached definitions,
evaluated function arguments, error paths, string scans, binary arithmetic and output rendering.

[Parsing and certificate checking](native-transfer/FRONTEND.md) have a separate
polynomial bound in the combined size of source and decoded proposal. The
checker groups repeated tuple alternatives and bounds iterations over
untrusted widths. [Lean proves](Audit.lean) that these changes preserve the
original decision on every input.

The design uses **certificate checking**. The Python worklist or the [Lean generator](native-transfer/GENERATION.md) proposes a set of possible values and calls. Lean proves that generation and verification together cost polynomial work in source length at fixed depth in the reference cost model. Lean checks that this set contains the initial states and is closed under all relevant rules. The proof works for *any* producer of candidate sets. A producer error can cause a rejection. It cannot make Lean certify an unsafe execution of the given named tree.

Both producers infer the required copy information from ordinary source. The [compiled incremental algorithm](native-transfer/INCREMENTAL.md) returns exactly the same certificate or refusal as the original list algorithm at every depth. The Python worklist watches actual object fields, including those added by later merges.

## Try it

With the package installed, run these commands from the repository root.
They print the minimum depth `2` and the result `21`.

```sh
nfj-depth --infer examples/fibonacci.nfj
nfj-depth -d 2 examples/fibonacci.nfj
```

## Check the proofs and compare producers

The depth tools default to a maximum duplication depth of 6. Use `-d N` or `--depth N` to change it. The Python analysis reports the peak it reached. Lean checks the proposed bound, so `VERIFIED d=6` means the program fits within 6.

Use Lean 4.19.0 and Python 3.10 or later. Start at the repository root.

```bash
cd research/duplication-depth
bash verify.sh
python3 depth.py examples/four.nfj
python3 certified.py examples/four.nfj
python3 certified.py -d 3 examples/grid.nfj
python3 certified.py -d 1 -e '<<Map> {x: x+1}> [1,2,3]'
python3 certified.py -d 1 ../../examples/paid.nfj
```

For `four.nfj`, the analysis reports depth 3 and the certificate verifies at the default limit of 6. To ask Lean for the minimum directly, use the [compiled checker with `--infer`](native-transfer/INCREMENTAL.md#minimum-duplication-depth). It prints `3` for the same file in a single run.

The verification script rebuilds every Lean module with `--trust=0` and warnings as errors, checks the seven kernel examples, runs the Python tests, then exercises certificate replay. [VERIFY.txt](VERIFY.txt) records a clean run. To build the Lean files alone use `bash build.sh`. Each run of `certified.py` derives a fresh certificate. The following command checks the same `FOUR` example at depth 2 and should fail.

```bash
python3 certified.py -d 2 examples/four.nfj
```

For inspection, split proposal and checking into two commands. Each JSON line contains a named tree, the requested depth and a separate finite proposal. When inspecting an externally supplied file, verify that the tree and the requested depth are the ones you intended.

```bash
python3 export.py examples/four.nfj > four.json
LEAN_PATH=. lean --run Main.lean explain < four.json
```

For the proof alone, generate one self-contained file and check it with Lean 4.19.0. This version includes the named checker and all seven kernel examples. The JSON adapter and Python tools live in the modular package.

```bash
python3 standalone.py > NewfoundJSON_Depth_Soundness.lean
lean --trust=0 -DwarningAsError=true NewfoundJSON_Depth_Soundness.lean
```

## Statement

For a proposed certificate generator `propose`, expression `e` and bound `d`, the public theorem has this type.

```lean
theorem certified_sound (propose : Expr → Nat → Option Evidence) {e d}
    (ok : certified propose e d = true) : Safe e d
```

Write $n$ for the named syntax size, including pattern nodes and literal magnitude bits. Define

$$N=4n^2+2,\qquad B=N(N+1)(2N+1)^d.$$

For every prefix of $m$ reduction steps ending in $v$, Lean proves

- $v$ has duplication depth at most $d$.
- The units in $v$, including reserves for unopened code, plus $m$ are at most $B$.
- The live tree size, including charged integer bits, is at most $4(B-m)$.
- The reduction relation is accessible from the initial expression. `no_infinite_run` spells out the sequence version.

[Depth.check_sound](Size.lean) also proves preservation of the inferred root result set. For any natural $k$, [Meter.lean](Meter.lean) charges each visited state, including the first and last, by $(1+\text{lowered source size}+\text{live tree size})^k$. Its total is at most

$$(B+1)(1+N+4B)^k.$$

Thus both the step count and cumulative cost under every fixed-degree polynomial charge are polynomial for fixed $d$ and $k$. Degree zero counts states. Degree one allows a full scan per state. The quadratic bound on lowering is proved by structural induction in [Size.lean](Size.lean). The factor $N+1$ in the budget pays for the calls introduced by a saturated map or filter.

## Proof guide

1. [Named.lean](Named.lean) resolves names and pattern leaves, computes free occurrences under nested lambdas, and converts function bodies to code with a separate slot per captured occurrence. It checks closedness and uniqueness of binding and value sites. The worklist cannot supply its own closure conversion.
2. [Model.lean](Model.lean) defines terms, history labels, inferred ports, syntax checking and potential. [Wire.lean](Wire.lean) makes the tables finite. A table need only be closed under propagation. No exact least-fixed-point or completeness claim is required.
3. [Copy.lean](Copy.lean) proves deep-copy preservation by induction on the actual finite value, even when abstract slots form cycles. The entire copied value, including saved callbacks and captures, costs at most $1/(w+1)$ of its old potential, where $w$ is the certified bound on fan-out. Lean verifies $w$ against source size.
4. [Fill.lean](Fill.lean) makes each use consume one slot. [Binding.lean](Binding.lean) proves that distributing pattern leaves and filling a body preserve typing and fit within the original argument and closure budget.
5. [Mapping.lean](Mapping.lean) charges each input once and proves the bound for all callback invocations together. [Filtering.lean](Filtering.lean) pays for testing and keeping the same item and tracks how survivors change positions. [Folding.lean](Folding.lean) accounts for the callback and argument pair at each turn while passing the previous result forward once. [Merge.lean](Merge.lean) permits nested collisions, transfer, dropping and reordering of fields. When combining two fields, it removes both before reinserting the result.
6. [Dispatch.lean](Dispatch.lean) checks every demanded function/argument pair. [Steps.lean](Steps.lean) proves the central one-step result. Each possible transition preserves its inferred port and **strictly decreases** potential. The transition relation cannot inspect the certificate or a depth limit.
7. [Integers.lean](Integers.lean) proves that exact signed addition, subtraction, multiplication and negation fit the bit-width rule. [Theorem.lean](Theorem.lean) derives accessibility and the prefix bounds. [Certified.lean](Certified.lean) quantifies over any producer. [Replay.lean](Replay.lean) relates successful replay to the decoded named tree.
8. [Queries.lean](Queries.lean), [PatternAudit.lean](PatternAudit.lean) and [Audit.lean](Audit.lean) implement the counted verification decision. [CheckTime](native-transfer/CheckTime.lean) bounds the nested loops. [Branching](native-transfer/Branching.lean) exhibits the exponential expansion in the earlier tuple check.

## Concrete checks

[Examples.lean](Examples.lean) contains closed named programs and certificates generated from `examples/four.nfj`, a two-by-two nested map, a filter, a product, Fibonacci, its scaled variant and a fold with an input-derived factor. Lean proves acceptance by kernel reduction with `decide +kernel`. [Witness.lean](Witness.lean) constructs proofs of four actual runs in the abstraction, independently of the general safety theorem.

| Program | Certified depth | Steps to data in the exhibited run |
|---|---:|---:|
| `FOUR := <TWICE> TWICE`, then `<<FOUR> INC> 0` | 3 | 18 |
| `<<<TWICE> Map> {x:x+1}> [[1,2],[3,4]]` | 2 | 16 |
| `<<Filter> Not> [true,false]` | 1 | 5 |
| `<<Fold> {[a,x]:a*x}> [1,[1,2]]` | 1 | 6 |

The witness driver chooses an admissible width for arithmetic. These traces establish reachability of data in the cost semantics. They make no claim about the precise numeral returned. The separate README compass example uses an additional `TWICE` and certifies at depth 3.

The replay tests cover 73 repository inputs, 35 additional cases, four examples and 27 corrupted proposals, including a missing copy of a closure capture. The original prototype test suite also runs. A failed check can be conservative because several possible flows share a slot.

## Filter

Both generators accept `Filter` as a value, a partially applied operation or a saturated call.
The [paid orders](../../examples/paid.nfj) example uses a callback and checks at depth 1.

| Program | Minimum depth | Value |
|---|---:|---|
| `<<Filter> Not> []` | 0 | `[]` |
| `<<Filter> Not> [true,false]` | 1 | `[false]` |
| `[x] := <<Filter> Not> [true,false]; [x,x]` | 2 | `[false,false]` |

The last example depends on an item moving from slot 1 to slot 0.
A checker that leaves each survivor in its original slot can miss the
second copy. The same issue arises when the survivor is a function.

For a nonempty array the checker charges one level to the items for two
uses, testing and possible retention. This is a static accounting rule.
The interpreter can share the underlying values. The predicate and its
captures follow the `Map` rule, with an extra level when called more than
once. An empty array requires neither kind of copy. Predicate results go
into a separate row. They never become elements of the output.

For an input of length $n$, item $i$ (counting from zero) can have $j$
survivors before it and $r$ after it, where $0\le j\le i$ and $0\le r<n-i$.
It can therefore occupy slot $j$ in an array of length $j+1+r$.
The checker considers all lengths from zero to $n$ and checks
$\binom{n+2}{3}$ possible moves before accounting for the possible values
at each slot. This cubic cost can matter for wide arrays. It avoids
enumerating $2^n$ Boolean masks. A predicate that always returns `false`
still incurs the conservative copy charge.

[`Depth.filter_sound`](Filtering.lean) proves that the pending tests and
any ordered sublist fit within the original potential. [`Step.preserve`](Steps.lean)
counts reductions inside the tests and the step releasing the result.
[`Carry.filterPay`](native-transfer/MapEval.lean) proves the native bound
using the sublist returned by the actual Boolean selection. A failing test
or a non-Boolean result can still cause a language error.
[`minimum_exact`](native-transfer/MinimumDepth.lean) continues to apply
to the extended Lean generator.

[The integration tests](native-transfer/check_gate.py) try every selection
of up to six items, compare both generators with the expected output order
and exercise function values moving into slot zero.

## Fold

Both producers support `Fold`, partial applications such as
`SUM := <Fold> {[s,x]:s+x}` and the `for` loops that expand to folds.
The step lambda takes a two-element pattern `{[acc,item]: ...}`.
Each use of an accumulator component must pass the ordinary copy checks,
including when the value comes back from the previous step.

In the [Fibonacci loop](../../examples/fibonacci.nfj), `[a,b]` becomes
`[b,a+b]`. One copy of `b` moves into the first slot. The other contributes
to a new integer. A sum or difference of two integers with at most $w$
magnitude bits has at most $w+1$ magnitude bits. Starting from `[0,1]`,
the pair therefore needs at most $n+1$ bits per component after $n$ turns.
The checker charges for the repeated callback and for copying `b`.
Its minimum is 2.

```sh
python3 depth.py ../../examples/fibonacci.nfj
native-transfer/.build/nfj-depth --infer ../../examples/fibonacci.nfj
native-transfer/.build/nfj-depth -d 2 ../../examples/fibonacci.nfj
```

The Python checker reports depth 2. After [building the native checker](native-transfer/#run-it),
the last two commands print `2` and `21`.

Depth measures the longest chain of copies. The checker uses a single
callback history for all positions of a fold. Each item contributes to the
same item slot. The accumulator slot includes the seed and every possible
step result. This can lose precision when different positions contain
different values. Every position still has a separate inclusion check.
The interpreter executes the original loop and the proof charges each turn.

| Program | Minimum depth | Value |
|---|---:|---|
| `<<Fold> {[a,x]:a+x}> [7,[]]` | 0 | `7` |
| `<<Fold> {[a,x]:a+x}> [0,[1]]` | 0 | `1` |
| `<<Fold> {[a,x]:a+x}> [0,[1,2,3]]` | 1 | `6` |
| `<<Fold> {[[s,n],x]:[s+x,n+1]}> [[0,0],[2,3]]` | 1 | `[5,2]` |
| `(s:=0;for row in [[1,2],[3,4]] (for x in row (s=s+x));s)` | 2 | `10` |
| [fibonacci.nfj](../../examples/fibonacci.nfj) | 2 | `21` |
| `<<Fold> {[a,x]:a+a}> [1,[0,0,0]]` | 2 | `8` |
| `<<Fold> {[a,x]:a*x+1}> [2,[3,4]]` | 1 | `29` |
| `<<Fold> {[a,x]:a*(x+1)+1}> [2,[3,4]]` | 1 | `46` |
| `<<Fold> {[[a,b],x]:[b,a+b*2]}> [[0,1],[0,0]]` | 2 | `[2,5]` |
| [subtotals.nfj](../../examples/subtotals.nfj) | 4 | `{"subtotals":[200,0,60],"total":260}` |

### Why repeated squaring fails

Starting from 2, squaring produces 4, 16, 256 and so on. The bit width
after $n$ turns is exactly $2^n+1$. Multiplication retains the larger
copy depth of its operands. In `a*a` both operands are copies, so the
result comes back one level deeper. [Depth.Squaring.rejected](Recurrences.lean)
proves that **no finite depth and no evidence table** can certify this
direct step on a literal seed and a nonempty array, for arbitrary site
numbers. The same file proves the numerical width formulas. An empty
array or a partial application executes no step and can still be certified.

```sh
python3 depth.py -d 12 -e '<<Fold> {[a,x]:a*a}> [2,[0,0]]'
```

### Mixed arithmetic

The update `a = a*(x+1)+1` changes 2 into 9 and then 46 on `[3,4]`.
Both `x+1` and `a+1` are sums, but only the second can feed the previous
state back into both factors.

```sh
native-transfer/.build/nfj-depth --infer -e '<<Fold> {[a,x]:a*(x+1)+1}> [2,[3,4]]'
native-transfer/.build/nfj-depth -d 1 -e '<<Fold> {[a,x]:a*(x+1)+1}> [2,[3,4]]'
```

These print `1` and `46`. The two [certificate producers](native-transfer/GENERATION.md)
can account for a sum, difference or division in either of two ways.

- **Keep the operand depths.** The result keeps the larger depth and
  inherits either operand's mark. An unmarked result has a digit allowance
  from the ordinary copy accounting. This works for `x+1`.
- **Use a fresh scalar.** The checker charges every operand use, then
  gives the result the operator's own depth and marks it. The
  [native trace proof](native-transfer/README.md#mixed-arithmetic)
  accounts for its actual digit growth. This works for the outer `+1`.

Multiplication always preserves operand depth and marks. It requires
**at least one unmarked factor** for every possible pair of operands.
Copies and negation preserve marks. Naming the factor `k := x+1` works,
as does reversing the product. Changing it to `k := a+1` fails because
the two factors can both depend on the growing state. A shared helper
or a nested fold may also cause conservative rejection when the analysis
cannot keep an independent factor unmarked.

[Affine.factor_width](Recurrences.lean) proves that, for any fixed
function $f$ of the item, the update $a = a f(x)+1$ gives

$$
\operatorname{bits}(a_n) \le \operatorname{bits}(a_0)
  + \sum_{i=1}^n \operatorname{bits}(f(x_i)) + n.
$$

This charges the widths of the actual factors. For $f(x)=x+1$,
[shifted_width](Recurrences.lean) bounds the result by the seed width
plus the total item widths plus $2n$. The proof covers arbitrary signed
integers. [Scaled.width](Recurrences.lean) bounds the widest component
of `[a,b] = [b,a+b*2]` by its initial maximum plus $2n$ bits.

### Structural duplication

The step `{[a,x]:[a,a]}` fails even at a high depth limit. Each turn
would double the number of copies of the seed. Counting uses alone
would miss a helper that does the copying.

```text
DUP := {y:[y,y]};
<<Fold> {[a,x]:<DUP> a}> [0,[1,2]]
```

The certificate gives one set of possible accumulator values for the
whole loop. It must include the seed and every possible step result,
and every step must accept that set in its first slot. In the example,
passing a result back through `DUP` demands another copy at every depth.
No finite limit closes the set. This check is conservative even for a
short literal array. It also counts both branches of an `If` and uses
inside nested closures. A shadowed name belongs to its own binder.

[Depth.fold_sound](Folding.lean) proves that expanding the fold preserves
the result set and fits the original potential. With more than one item,
the checker charges a copy level for the step closure and the pair built
at each position. The previous result passes into that pair once.
[Carry.foldPay](native-transfer/FoldEval.lean) proves the corresponding
bound for the native loop, including failures. The
[minimum-depth theorem](native-transfer/MinimumDepth.lean) covers these
rules too. The [integration tests](native-transfer/check_gate.py) check
96 generated folds, 36 additive recurrences, 36 mixed recurrences,
72 cases with independent factors and four Fibonacci arrays up to length 1,024 against independent results.

### Long arrays

In the Fibonacci example the producer emits four call answers and six
copy records for both 2 and 1,024 items. The item rows still grow with
the input. [The test](native-transfer/check_gate.py) compares table
sizes and checks both producers against an independent recurrence.

To measure proposal generation and validation without evaluating the fold,
run the following from this directory after building the native checker.

```sh
python3 native-transfer/benchmark.py --reps 3 --fold 32 64 128 256 512 1024 2048 4096 8192
```

The table gives median milliseconds after two warmups in one compiled
process at depth 2 on Linux x86-64. The two revisions were
[`c8da6d8`](https://github.com/wlad-svennik/NewfoundJSON/commit/c8da6d8f3241c581d10107f045dffeeb332d3d1f) and
[`62075b5`](https://github.com/wlad-svennik/NewfoundJSON/commit/62075b5334d84f3da36e08cc46b294668ee586ea).
Only 32 and 64 items were timed on the earlier revision. These are local
measurements, with no general latency guarantee.

| Items | Previous checker (ms) | Shared callback (ms) |
|---:|---:|---:|
| 32 | 222.961 | 0.837 |
| 64 | 3,182.424 | 1.415 |
| 1,024 | — | 35.408 |
| 8,192 | — | 1,215.156 |

## Exact boundary

The separate [bounded work and size checker](../output-size/README.md#bounded-left-fold)
computes a bound for a specific program and input schema.

- The verified input is the named, site-labelled tree `Depth.Expr`. The external Python front end parses text, checks the original stratification and finitary conditions, expands local bindings and infix operators, turns top-level definitions into nested applications, numbers sites, interns keys and replaces literals by sizes. Checking an already supplied JSON request certifies the tree it contains. For source text, [the checked runner](native-transfer/) also requires Lean to verify the structural correspondence with the native parse.
- The verified execution relation works with sizes and possible control flows. It covers either conditional branch, short-circuiting, object lookup and fallbacks, both evaluation orders, curried maps, filters and folds, captured callbacks and recursive merge. It abstracts concrete scalar answers. Function bodies open on invocation. Errors can stop a run. Certification does not imply successful output or bound a future unchecked call.
- The bound concerns this explicit reduction and cost model. The [native result](native-transfer/Complete.lean) supplies a separate cost model and bounds rendered output. The [primitive theorem](native-transfer/PolynomialWork.lean) covers explicit Lean algorithms. Python evaluation, the external runtime and wall-clock time remain outside these proofs. No theorem claims that Python's original stand-alone `depth.check` is correct on its own, that inference is complete, or that its running time has been mechanised. Use `certified.py` to require Lean's approval.
- [Accounting.lean](Accounting.lean) contains the earlier abstract accounting result. The main proof uses its weights directly. It does not assume that an execution projects to an accounting trace. The checked proof uses only the ordinary Lean dependencies listed in the log. The four concrete run proofs report no axioms.

## Shared files

The checker uses the repository’s [Python front end](../../NewfoundJSON.py).
Its tests read the [interpreter corpus](../../native/programs.json),
[failover](../../examples/failover.nfj) and [overlay](../../examples/overlay.nfj)
alongside the local [self-application](examples/four.nfj) and
[compass grid](examples/grid.nfj) examples.
