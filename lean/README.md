# Strong normalisation for NewfoundJSON

Every expression accepted by the formal level checker has **no infinite reduction sequence** under `NewfoundJSON.Language.Reduce`. The theorem allows reduction under a lambda, in its argument and in either branch of a conditional. It assumes no evaluation strategy, fuel bound or sandbox.

[NewfoundJSON.lean](NewfoundJSON.lean) is the entire proof. It uses Lean 4.19.0 and the bundled standard library. The nine [example certificates](Certificates.lean) are separate from the proof.

## Check it

With Lean 4.19.0 on your path, run either command from this directory.

```sh
lean NewfoundJSON.lean
```

For the proof and all certificates, with imported modules rechecked and warnings treated as errors, run

```sh
sh check.sh
```

[CHECK.log](CHECK.log) records a successful run. The axiom report for the main theorems lists only Lean's `propext` and `Quot.sound`. The proof has no holes, custom axioms or native decision procedures. Neither command requires Python.

## What the theorem says

In the namespace `NewfoundJSON.Language`, the explicit no-infinite-sequence result is

```lean
theorem no_infinite_reduction {t} (h : checked t = true) :
    ¬ ∃ f : Nat → Tm, f 0 = t ∧ ∀ i, Reduce (f i) (f (i+1))
```

The stronger, reusable induction principle is `Language.strong_normalisation`. It takes a derivation of `Level Γ k t`, including for open expressions, and gives accessibility under the converse of `Reduce`. The theorem `check_sound` supplies such a derivation from a successful executable check.

The syntax admits loops before checking. In `Examples`, Lean proves that the usual Ω reduces to itself, that Ω lacks a level derivation in every context, and that both `<TWICE> TWICE` and `<TWICE> Map` are strongly normalising. It also checks the substitution order in the two-argument pattern of `THEN`.

## Why the proof works

In `<$f> $x`, if the argument is at level $k$, the function is at level $k+1$ and the result is back at $k$. Use that difference to define a family of predicates on raw terms. Write $SN(t)$ for accessibility under the auxiliary reduction relation. Write $f\,a$ for application.

$$
\begin{aligned}
 R_0(t) &:= SN(t), \\
 R_{n+1}(f) &:= SN(f) \land \forall a,\ R_n(a) \Rightarrow R_n(f\,a).
\end{aligned}
$$

The application case follows immediately. The substantive work is to prove that the other constructs preserve these predicates under substitution.

1. **Integer levels.** Each finite derivation supplies a lower bound. For every sufficiently low floor $d$, a term at level $k$ satisfies $R_{k-d}$ under a suitable substitution. The floor can move down when two subterms have different minima. For a closed global, moving the floor with the use site preserves the relative height. See `Sound` and `fundamental`.
2. **Binding.** The substitution lemmas handle arbitrarily nested tuple patterns. A high binder needs reducibility at its assigned height. A low variable can occur at many heights because `Matches.low` requires [finitary values](../README.md#the-stratification-rule) at runtime. The lemma `Data.red` proves that their formal representations belong to every $R_n$.
3. **Arbitrary reduction order.** A beta redex might first reduce inside the function body or the argument. The proof of `red_beta` uses accessibility of both. `sn_reflect` and a matching data witness supply accessibility of the open body.
4. **Arrays and objects.** The auxiliary relation `Step` permits extra projections from a pair. This makes reducibility pass to components. The tail case of `red_mapper` then follows by accessibility. Object lookup recovers reducibility one height lower. `Mix.red` proves that reassembling and recursively merging fields preserves reducibility.
5. **Left folds.** `foldTerm` expands a fold into successive calls on pairs. Given a callback in $R_{n+1}$ and a seed and array in $R_n$, `red_foldTerm` projects out the head and tail and applies the callback to the pair of the accumulator and head. The new accumulator is back in $R_n$, so induction continues on the tail. `red_folder` handles a partially applied fold, including reductions inside the callback and the argument.
6. **Direct operations.** `Language.simulate` converts each `Reduce` step into a **nonempty** path of auxiliary steps. In particular, `map_path` handles a whole array in one source contraction, including the empty array. `Language.transfer` proves accessibility for direct reductions.

### Selection and checked callback results

After erasing Boolean payloads the direct relation for `Filter` can
expose the array of predicate calls (`Reduce.tests`) or return an ordered
sublist (`Reduce.filter`). The first alternative justifies descending into
any callback. The second covers every successful selection. The auxiliary
mapper can keep a head or skip it, with both choices recursing on the tail.
`red_mapper` proves reducibility and `filter_path` simulates each sublist
by a nonempty path. The [named relation](../native/Correspondence.lean)
links the actual Boolean answers to the selected items.

The parser expands `{e}` using one object, a low binder and a lookup.
`Matches.low` still requires data. [Promotion.lean](../research/level-span/Promotion.lean)
proves the result equivalence and the level calculation for this expansion.

## Formal scope

The formal language keeps binding structure, signed levels, pattern shapes, high and low substitution, arrays, objects and fallback functions, application, conditionals, curried Map, Filter and Fold, and nested merges. Acyclic globals are expanded at their uses. Their independent shifts are justified by the global case of `fundamental`.

The model erases key names and scalar payloads. A lookup may select any existing field. An object with a fallback may also take that fallback. `Keys` may return arbitrary closed data in this abstraction. Its concrete evaluation always returns an array of string literals. A scalar primitive, including `Join`, may return an atom, and a conditional may select either branch. `Mix` permits arbitrary finite selections, combinations and reassemblies of the inputs. These choices let the proof ignore what specific number, key or collision policy is used.

The [native Lean evaluator](../native/README.md#what-lean-proves) uses this theorem to justify its recursion. Its [soundness proof](../native/Engine.lean) relates successful runs on parsed expressions to this reduction relation. The Python implementation is tested against the native interpreter. Full equivalence between the two implementations remains unproved. A stuck application counts as a normal form. Strong normalisation alone does not guarantee successful JSON output, confluence or a feasible resource bound.

## Reproduce the examples

The [paid orders](../examples/paid.nfj) certificate combines selection with a checked callback result. Other certificates cover failover, overlay, the compass grid, four turns, a nested pattern with both kinds of variable, shadowing and the [local binding swap](../README.md#local-bindings). The [subtotals certificate](../examples/subtotals.nfj) uses a partially applied Fold inside Map and again on the result. Each certificate checks both the final expression and a collection containing every top-level definition, including unused ones. The swap checks the nested lambda applications produced by expanding local `:=` bindings and `=` updates.

The optional [exporter](export_examples.py) uses Python 3.10+ and imports the parser from a trusted local checkout. It expands closed globals by Lean definitions and converts variables to de Bruijn indices. It does not embed Python evaluation results. The generated proofs use Lean's `decide` on the formal checker. The exporter itself is outside Lean's trusted proof.

To reproduce the certificates, set `repo` to the directory containing `NewfoundJSON.py`.

```sh
repo=/path/to/NewfoundJSON
python3 export_examples.py "$repo" > Regenerated.lean
cmp Certificates.lean Regenerated.lean
```

To generate and check certificates for your own files, pass the files after the checkout path.

```sh
python3 export_examples.py "$repo" "$repo/examples/failover.nfj" > MyPrograms.lean
lean -o NewfoundJSON.olean NewfoundJSON.lean
LEAN_PATH=. lean MyPrograms.lean
```
