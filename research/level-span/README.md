# A hierarchy from stratification levels

[Lean theorems](Hierarchy.lean) · [Global Flatten](#global-flatten) · [Strict inclusion](FlattenHierarchy.lean) · [Check from source](#reproduce) · [Build log](VERIFY.txt)

How much can a single `Fold` do? Let `INPUT` be a flat array of $m$ zeros.
These examples have just one occurrence of `Fold` each. The entries count
zero leaves in the output, including duplicates.

| Level span | What the step doubles | Leaves | $m=1$ | $m=2$ |
| ---: | --- | ---: | ---: | ---: |
| 2 | copies of a tree | $2^m$ | 2 | 4 |
| 3 | applications of the tree duplicator | $2^{2^m}$ | 4 | 16 |
| 4 | iterations of function squaring | $2^{2^{2^m}}$ | 16 | 65,536 |
| 5 | iterations operating one level higher | $2^{2^{2^{2^m}}}$ | 65,536 | $2^{65536}$ |

At span 2, duplicate the tree on every step.

```text
<<Fold> {[$a,i]: [$a,$a]}> [0, INPUT]
```

At span 3, square a function on every step. After $m$ steps the
function applies `DUP` exactly $2^m$ times.

```text
DUP := {$x: [$x,$x]};
TWICE := {$f: {$x: <$f> <$f> $x}};
F := <<Fold> {[$f,i]: <TWICE> $f}> [DUP, INPUT];
<F> 0
```

At span 4, change the seed to `TWICE` and the last line to
`<<F> DUP> 0`. At span 5, keep that seed and finish with
`<<<F> TWICE> DUP> 0`. The [generator](demo.py) gives the entire family.

## Mutable functions

One loop at span 2 can double a tree each time through the input.

```text
(a := 0; for _ in INPUT (a = [a,a]); a)
```

At span 3, double the number of times a function acts. An assignment
reads the previous value of `$f`, so the new function applies the old
one twice. The outer angle brackets let us apply the final function to 0.

```text
<(
  $f := {$x: [$x,$x]};
  for _ in INPUT ($f = {$x: <$f> <$f> $x});
  $f
)> 0
```

[Blocks.lean](Blocks.lean) proves the exact interval conditions for the
native parser's expansion. At a block rooted at 0, a binding needs level
1 and a loop needs level 2. The initialiser, items, update expressions
and result all start at 0. Nesting a loop inside another therefore costs
no further level by itself. The demo checks both examples and higher
members of the same family against the predicted trees.

## Callback results and selection

Consider `{$f: {<$f> 1}}`. Relative to the outer lambda, the parameter
is bound at −1. Inside the result braces the call sits at −2, so the
callee is back at −1. The generated lookup uses level 0. The whole
lambda therefore has span 2.

[Promotion.lean](Promotion.lean) proves an exact statement about the
parser's `promote` term. An evaluation returns `v` if and only if the
inner expression returns `v` and `pureJSON v` holds. Linking globals
and substituting arguments commute with this expansion. The interval
at result level *k* includes *k* − 1, *k* + 1 and the full interval of
the inner expression rooted at *k* − 1. Thus a small result cannot hide
a high-level computation.

`<<Filter> f> xs` and `<<Map> f> xs` have identical intervals. Their
counted traces both contain every callback evaluation. A filter also
requires [a Boolean decision for each item](../../native/Correspondence.lean).
The retained items form an ordered sublist. [Builtin.lean](Builtin.lean)
proves that even retained higher-order values obey their original bound.
The strictness witnesses below still separate the enlarged classes.

## Keys and Join

`<Join> [",", <Keys> INPUT]` has span 1. Even after a sequence of merges,
`Keys` can emit only distinct explicit names from the input or the fixed
source. A fallback adds no names. A string computed by `Join` can select a
field but cannot create a new field name.

The separator can itself be computed. For example, if `INPUT` is an array
of $m$ one-byte strings, `<Join> [<Join> ["", INPUT], INPUT]` returns $m^2$
bytes. The inner join produces an $m$-byte separator, and the outer join
copies it into each of the $m-1$ gaps when $m>0$. The array length bound
keeps this extra factor polynomial.

## Statement

Write $E_0(x)=x$ and $E_{i+1}(x)=2^{E_i(x)}$. Fix a checked program
$P$ in [NewfoundJSON](../../README.md), including `Fold`, `Filter`,
`{e}`, `Keys`, `Join` and global `Flatten`. Vary its input, a finite JSON tree of size $n$.
Count repeated copies separately.

**Upper bound.** For level span $H$ there is a polynomial $p_P$ such
that the expanded result size and the number of evaluation events in
every successful run are both at most

$$
E_{\max(0,H-1)}(p_P(n)).
$$

**Strictness.** Let $\mathcal C_H$ contain the transformations on finite
arrays of pure JSON definable at span at most $H$. The same program must
return the prescribed pure result on every such input. Lean proves

$$
\mathcal C_H \subsetneq \mathcal C_{H+1}\qquad\text{for every }H\ge 0.
$$

The first inclusion is strict even though both levels have polynomial
upper bounds. `INPUT == []` has span 1. At span 0 an application is
impossible. If the result of a span-0 program is a literal, that literal
cannot distinguish two input arrays. The proof follows this observation
through arbitrary chains of global definitions.

For each $H\ge2$ the single-`Fold` program at span $H$ returns exactly
$E_{H-1}(m)$ zero leaves on any input array of length $m$. Fix any
lower-span competitor. On all sufficiently long flat arrays of zeros,
the witness exceeds **both** the output size and the work of every
successful run of that competitor. The threshold can depend on the
competitor. This separates the transformations even when the competing
program uses a different algorithm.

## Global Flatten

Without `Flatten`, output arity is at most $n+K_P$ at **every** span.
This rules out a flat array of $m^2$ zeros on all arrays of length $m$.
Take the input itself to be $m$ zeros, so $n$ grows linearly in $m$.
With one global flattening, the following span-2 program achieves exactly
that transformation.

```text
<Flatten> <<Map> {x: <<Map> {y: 0}> INPUT}> INPUT
```

Each map constructs one dimension. Flattening concatenates the rows
once, preserving the order and level of each element. The wrapper has
the interval of an ordinary application. Its argument stays at the
result level and the head is one level higher. The static check permits
the wrapper only at a whole global definition or the final result.
A terminal call counts as a fresh global followed by a lookup.

If a bound $M$ holds for the number of rows and for each row's length,
the new array has length at most $M^2$. Ordinary expressions preserve
the current bound. With $r$ flattenings this gives

$$
\operatorname{arity}(v) \le (n+K_P)^{2^r}.
$$

The exponent is sharp. Start with an array of $m$ zeros and square the
length once at each declaration. All these definitions have span 2.

```text
A := <<Map> {x: 0}> INPUT;
B := <Flatten> <<Map> {x: A}> A;
C := <Flatten> <<Map> {x: B}> B;
C
```

For $m=3$ the lengths are 3, 9 and 81. In general producing
$m^{2^r}$ zeros for every input length requires at least $r$
flattenings, even with arbitrarily high fixed span. A flat array of
$2^m$ zeros remains impossible for any fixed program. The output **tree**
may still have exponentially many leaves, as in the first example above.

The [proof](SafeFlatten.lean) bounds each prefix at every width above its
current bound. It can therefore carry functions stored in the rows into
later computations without treating a large intermediate value as a
fresh input. Squaring the width a fixed number of times changes the
polynomial inside the tower and preserves its height.

## Why unrestricted array concatenation changes the bound

Suppose a hypothetical `<Concat> [a,b]` appended two arrays. Starting
from `[0]`, each iteration of the inner fold would double the length
of a **flat** array. The outer fold could iterate over every new entry.

```text
<<Fold> {[$a,$i]: <Concat> [$a,$a]}> [[0],
  <<Fold> {[$a,$i]: <Concat> [$a,$a]}> [[0], INPUT]]
```

For three inputs the first fold would give eight zeros and the second
would give 256. In general the length would be $2^{2^m}$ at span 2,
exceeding the single exponential allowed there on flat inputs of zeros.

[ConcatBoundary.lean](ConcatBoundary.lean) checks the span of this
hypothetical syntax, calculates the lengths using list append and left
fold, and separates it from the core language. Global `Flatten` also
rules out this example because the calls would occur inside callbacks.
[Shift.lean](Shift.lean) shows why assigning the argument a fixed level
offset would be insufficient. A low accumulator can still double at
that level, and chaining folds can increase the tower height at constant
span. [Cap.lean](Cap.lean) studies an alternative fixed runtime budget
for that example only. The implemented rule needs no runtime length cap.

## What Lean checks

| Result | Where to look |
| --- | --- |
| Data checks, level intervals and normalisation for `{e}` and `Filter` | [Promotion.lean](Promotion.lean), `promote_iff`, `promote_levels`, `filter_levels`, `promote_normalises` and `filter_normalises` |
| Every key enumeration uses distinct names from the source and input | [KeyMerge.lean](KeyMerge.lean), [KeySupport.lean](KeySupport.lean), [Upper.lean](Upper.lean), `limit_execution` |
| UTF-8 bounds for emitted keys and repeated separators | [Strings.lean](Strings.lean), `keys_cost` and `join_size` |
| Selection preserves the logical bound and charges all predicates | [Builtin.lean](Builtin.lean), `sublist_val` and `partial_filter` |
| Execution of block bindings in source order agrees with their translation into nested applications | [State.lean](State.lean), `store_iff` and `block_iff` |
| Exact interval conditions for assignments, loops and their enclosing blocks | [Blocks.lean](Blocks.lean), `assignment_levels`, `for_levels` and `loop_in_block` |
| Exact extrema, and agreement between cached intervals and full global expansion | [Span.lean](Span.lean), `exact_bounds` and `program_eq` |
| The counted relation erases to exactly the existing `Native.Exec` semantics | [Upper.lean](Upper.lean), `counted` |
| Fixed-program bounds, including a corollary for successful `Native.run` calls | [Hierarchy.lean](Hierarchy.lean), `span_upper` and `native_bound` |
| Definition of the transformation classes and strictness for all natural spans | [Strict.lean](Strict.lean), `Defines` and `hierarchy` |
| Each output literal costs at least one event in aggregate | [Work.lean](Work.lean), `leaves_le_events` |
| Linear arity bound without flattening and the quadratic counterexample | [Upper.lean](Upper.lean), `output_arity` and [ConcatBoundary.lean](ConcatBoundary.lean), `no_square` |
| Higher-order elements, width and the tower bound with global flattening | [SafeFlatten.lean](SafeFlatten.lean), `flat_val`, `program` and `span_upper` |
| Exact count of flattenings, arity and work bounds for the native runner | [FlattenTransfer.lean](FlattenTransfer.lean), `counted`, `fast_decls`, `executable_bound` and `text_bound` |
| Quadratic flat arrays, strictness at every span and impossibility of exponential flat arrays | [Rows.lean](Rows.lean) and [FlattenHierarchy.lean](FlattenHierarchy.lean), `separation`, `hierarchy` and `no_exponential` |
| Minimum number of flattenings to attain each exponent | [Width.lean](Width.lean), `achieves`, `necessary` and `exact_cost` |
| Span and length for hypothetical unrestricted concatenation | [ConcatBoundary.lean](ConcatBoundary.lean), `levels`, `flat_length` and `outside` |
| Exactly one `Fold`, exact span, leaf count, work lower bound and eventual dominance | [Hierarchy.lean](Hierarchy.lean), `Witness.sharp` and `Witness.dominates` |

The store equivalence starts with the block's list of bindings after
each loop has been translated to a binding whose right-hand side uses
`Fold`. It covers the effect of evaluating all the right-hand sides,
including shadowing and tuple assignments.

The formal statements start at the [named syntax](../../native/Named.lean).
They require the [scope and stratification check](../../native/Checker.lean)
with `INPUT` in scope, plus [`Regular`](Scope.lean). This condition rules
out internal reference nodes and requires a fixed list of cells for an
array tail, allowing a final fallback lambda. A hand-built syntax tree
cannot splice a variable directly into the tail. The proof assumes this
shape condition and leaves parser correctness separate. `pureJSON` tests
for data constructors, without validating literal spellings.

[`sz` and `T`](Trace.lean) specify the units. Size counts expanded syntax
nodes with UTF-8 lengths for literal tags, payloads and field names.
Work counts rules in a successful [named derivation](../../native/Correspondence.lean),
including eager definitions, calls and evaluation of map, filter and fold bodies.
Scalar arithmetic, lookup, recursive merge and `Join` each take one dispatch
event. `Keys` takes one dispatch plus one event for each name emitted.
`Flatten` costs one dispatch plus one event per row and emitted entry.
Counting starts after binding the data to `INPUT`. The witnesses have
derivations in the named semantics. The executable corollaries take
successful runs of `Native.run` for ordinary programs and
`Native.Flatten.run` for the extended language to counted derivations.
`text_bound` gives both bounds for `Native.evalText` when the parser
returns a pure `INPUT` binding followed by the fixed transformation.

These results concern fixed-source data complexity. They give no claim
about parser time, peak memory, arbitrary reduction strategies or elapsed
time. The [plan checker](../output-size/) computes separate numerical
budgets for specific programs. The [hypothetical Range extension](RANGE.md)
and its comparison with System T remain a paper argument.

[Proof outline and Lean guide](PROOF.md)

## Measuring the span

Start each root at 0. Use the [core rules](../../lean/NewfoundJSON.lean)
after desugaring local bindings, blocks, `if`/`else`, `{e}` and arithmetic. An application raises the function
child by one, leaving the argument unchanged. Lambda bodies and object
fields go down one. Array entries stay put. Include the object field-list
terminator even for an empty object. Treat the external data parameter
`INPUT` as an atom at each occurrence.

Replace each use of a global by its defining expression **at the level of
the use**. Take the largest level minus the smallest in that expanded
tree. Take the maximum of these spans over the result and all top-level
definitions since even unused definitions are evaluated. It is unnecessary
to build the expanded tree. A reference to a definition with interval
$[a,b]$ at level $k$ contributes $[k+a,k+b]$. Cache one interval per
definition and take unions as the source is traversed.

For example, `A` below occupies $[-2,0]$. The occurrence of `A` in
function position in `B` spans $[-1,1]$, while its argument spans
$[-2,0]$. Thus `B` spans $[-2,1]$. The same calculation gives `C` span 4.

```text
A := {$f: {$x: <$f> <$f> $x}};
B := <A> A;
C := <B> A;
C
```

Counting brackets in each definition separately would assign these
definitions a maximum span of only 2. The discrepancy can grow arbitrarily.

## Proof of the lower bound

Let $D$ duplicate a tree and let $S(f)=f\circ f$. For every endofunction
$f$, induction on $m$ gives $S^m(f)=f^{2^m}$, with powers denoting
composition. Span 2 directly computes $D^m(0)$. Span 3 computes
$S^m(D)(0)$. For span $H\ge4$, use $S^m(S)$, apply the result to $H-4$
further copies of $S$, then to $D$ and finally to 0. Each application
to $S$ replaces an iteration count $k$ by $2^k$. Applying the resulting
duplicator to zero adds the last exponential in the leaf count.

For $H\ge3$ the fold result is used at level $H-2$ with the final output
at zero. The step is at $H-1$ and `Fold` itself at $H$. The expanded
copies of `TWICE` descend two levels from their use sites, all of which
are at least 2. `DUP` descends one level from level 1. This gives precisely
the interval $[0,H]$. The direct span-2 example has the same endpoints
with $H=2$. Finally $E_{H-1}(m)$ eventually exceeds
$E_{H-2}(p(m))$ for every polynomial $p$.

## Reproduce

From this directory, run `./verify.sh` with Lean 4.19.0. It builds
the hierarchy and its dependencies from source in a temporary directory
with `--trust=0` and warnings as errors. The only reported axioms for
the main theorems are `propext`, `Classical.choice` and `Quot.sound`.

For the examples with Python 3.10 or later, run

```sh
python3 span.py -e '<<Fold> {[$a,i]: [$a,$a]}> [0, INPUT]'
python3 span.py ../../examples/subtotals.nfj
python3 span.py ../../examples/pairs.nfj
python3 -m unittest test_span
python3 demo.py
# Optional, after building ../../native/nfj
python3 demo.py --native
# With Lean 4.19.0 and the modules built by ../../native/build.sh
python3 compare.py
```

The calculator uses the prototype parser and static checks. It does not
evaluate the source. The demo checks the named and mutable programs above and the inline terms
used in [Witness.lean](Witness.lean) against an independent construction
of the entire tree. It skips towers above 65,536 leaves.
`compare.py` checks the span calculator with `--trust=0` and compares
both implementations on the native corpus, examples, tower family
and a chain of 70 global applications. The Lean driver assumes a
statically valid source. Its correctness theorems start at the syntax tree.

Meyer and Ritchie's [LOOP hierarchy](https://www.cs.cornell.edu/courses/cs6110/2012sp/MeyerAndRitchie-67.pdf)
also uses syntax to bound computation. The two indices measure different
things. In particular the examples here have identical loop nesting.
