# Generating certificates in polynomial time

Fix a duplication depth $d$. The reference Lean function [`generate`](Generate.lean) takes NewfoundJSON source and a depth. It either returns a checked request containing the certificate or declines to certify the program. The cost bound depends on the UTF-8 source length alone. It covers both outcomes.

For example, consider `(x := 1; [x,x])`. The two uses of `x` each require a copy. The generator records these as separate copy obligations. At depth zero the checker rejects the proposal. At depth one it accepts. No evaluation of the original program is needed to construct the evidence.

## Statements

All four theorems are in [SourceTime.lean](SourceTime.lean), in the namespace `Carry.Gen`.

| Theorem | Guarantee |
|---|---|
| `generation_polynomial` | For every fixed depth and formatter fee, one polynomial in source bytes bounds the work of producing the proposal **plus** its decoded size before verification. |
| `certification_polynomial` | A polynomial in source bytes bounds generation, reparsing, tree matching and verification. |
| `certificate_sound` | Every returned certificate passes `Depth.check` at the requested depth. Its tree is aligned with the native parse of the original text. |
| `source_polynomial` | One polynomial in source bytes also covers the counted evaluation and rendering work. Each reported value or language error agrees with the ordinary native interpreter. |

The proof uses the earlier [polynomial predicate](PolynomialWork.lean), generated from constants, the input length, addition, multiplication and fixed powers. No certificate, runtime trace, bound on the number of rounds or acceptance hypothesis is supplied by the caller.

## Why saturation stops

[Propagate](Propagate.lean) derives facts about possible results, children, calls, answers, copies, merges and captures. A call answer needs at most three tags, for the function, argument and result. All facts fit into three tag positions, one signed index and a choice of seven relations.

For a native tree of size $p$ after wrapping the top-level definitions, set $m=8(p+1)$. The algorithm restricts site numbers, widths, reserves and the magnitudes of indices to $m$. A history has at most $d$ signed stamps. The finite cover in [FactSpace](FactSpace.lean) has at most

$$
L=2(m+1),\qquad A=13(m+1)^2(1+L)^d,\qquad U=7A^3 L
$$

possible rows. The two signs of zero can coincide in this upper bound. [`fact_order`](SourceTime.lean) gives $U=O_d((m+1)^{7+3d})$. This counts possible rows, not elapsed time. The executable never constructs the cover.

[Saturate](Saturate.lean) inserts only new legal facts. A changing round strictly increases the size of a duplicate-free table. Within $U+1$ rounds the algorithm reaches an unchanged table. Lean proves that the exhaustion branch is unreachable. [`stable`](GenBound.lean) proves that another round of these rules leaves the final table unchanged. The independent checker still verifies all obligations, including copies that would exceed $d$.

Each round reads the existing facts and applies the rules to the syntax and the demanded calls. [RuleTime](RuleTime.lean) bounds the number of loop visits and candidate facts, including repeated and discarded candidates. Tuple binding filters a table at each pattern child. It avoids enumerating the paths that reach that child. The source-derived width limit bounds `Map`, `Filter` and `Fold`. A filter checks the possible output lengths, reuses the callback rules for its tests and propagates [each feasible survivor position](../README.md#filter) into the corresponding output row. The scan for these moves uses three loops bounded by the input width.

For [folds](../README.md#fold), the generator adds the seed to the
return port. All positions of the same fold use a common abstract pair.
Its first slot reads the return port. Its second receives every possible
item, and the step result flows back to the return port. This gives a
loop invariant when the table stops growing. For two or more positions
the pair and callback use one shared copy stamp, `-1`. Every input
position still contributes a separate flow obligation. Maps and filters
retain their per-position stamps.

## Choosing a representation for arithmetic

[Generate](Generate.lean) uses the ordinary copy depths for arithmetic
when the program has no `Fold`. With `Fold` but no product, it treats
sums, differences and divisions as fresh scalar calls. With both
operations present, it chooses per expression.

In `a*(x+1)+1` the inner `+` can keep its operand depths. The outer `+`
reads `a` and gets a fresh scalar. To choose between the two, the generator
treats the first pattern in a possible two-slot step lambda as state.
It follows immediate lambda applications, including `:=` bindings and destructured
tuples, and removes shadowed names on entering a scope. `readsState` checks
the free occurrences in an operand. Equality and inequality continue to
use scalar calls because they can compare structured values.

These syntactic hints can lose precision, particularly for higher-order
calls. [independent_ranked and product_ranked](Generate.lean) describe
the choice made by the translator. The [gate](Gate.lean) then checks the
actual operators, copy obligations and marks. A factor proposed as
independent still needs a verified digit allowance. [execution_sound](FastPath.lean)
covers the result of a validated request from any producer.
[The width proof](README.md#mixed-arithmetic) bounds each product using
the smaller digit count. Neither the tag domain nor the inference cap
depends on the choice of arithmetic representation.

## Size and work

[ConvertSize](ConvertSize.lean) bounds the named tree, key list, positions and annotations obtained from the native parse. The converter reserves four bits per decimal integer digit. [PackSize](PackSize.lean) bounds the resulting evidence in the checker's own size measure. This includes the history entries, integer widths and every occurrence in a result list. These bounds distinguish a generated proposal from an arbitrary supplied certificate, which may contain unlimited padding.

[GenBound](GenBound.lean) charges for translation, lowering, scans, projections, equality and membership, repeated list appends, duplicate removal and writing the request. Its local charges are conservative. A projection can scan an entire port on every row. Each rule visit allows for copying a list as long as the total number of visits. The parser proof bounds $p$ quadratically in source size, including the names propagated through nested loops. Substituting the output bound into the checker theorem gives the source-only result.

## Run it

From the repository root with Lean 4.19.0 and Python 3.10 or later, run

```sh
cd research/duplication-depth/native-transfer
bash verify.sh --keep
python3 checked.py --lean ../examples/four.nfj
python3 checked.py --lean -d 1 -e '<<Map> {x:x+1}> [1,2,3]'
python3 checked.py --lean -d 1 -e 'x:=1; [x,x]'
```

These return `4`, `[2, 3, 4]` and `[1, 1]`. The first command uses the default limit of 6. Adding `-d 2` to that command or changing the last limit to 0 causes rejection.

The `--lean` option sends only the source and depth to [the compiled runner](FastCLI.lean). Generation and validation exchange an in-memory Lean value. The [incremental implementation](INCREMENTAL.md) produces exactly the same proposals as the reference generator for every input. The default uses the Python worklist. The verification script compares both paths on the same inputs, including filters and folds, and tests the Lean generator on invalid inputs and insufficient bounds.

[GenTests](GenTests.lean) checks successful fixed points, rejected programs and syntax costs. [VERIFY.txt](VERIFY.txt) records the checks.

## Scope

The proof covers the stated source cost model for the Lean algorithm. The local scan allowances are explicit modelling choices. The proof does not analyse Python execution, transporting the input and result, the separate ordinary stratification and finitary checks, compilation, runtime allocation, I/O or processor instructions. The gate can reject a program for which some other certificate exists. No completeness result or universal equivalence to the Python producer is assumed or claimed. The polynomial guarantee requires fixed $d$.
