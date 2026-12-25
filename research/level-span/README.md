# A hierarchy from stratification levels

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
DUP = {$x: [$x,$x]};
TWICE = {$f: {$x: <$f> <$f> $x}};
F = <<Fold> {[$f,i]: <TWICE> $f}> [DUP, INPUT];
<F> 0
```

At span 4, change the seed to `TWICE` and the last line to
`<<F> DUP> 0`. At span 5, keep that seed and finish with
`<<<F> TWICE> DUP> 0`. The [generator](demo.py) gives the entire family.

## Statement

Write $E_0(x)=x$ and $E_{i+1}(x)=2^{E_i(x)}$. Fix a stratified program
$P$ in the [language with Fold](../../README.md#fold) at
[revision 9e9f1d3](https://github.com/wlad-svennik/NewfoundJSON/tree/9e9f1d37fe53f66647df06349d0a69d8fcea6d5d).
Vary its **data** input, a finitary JSON tree of size $n$. Count tree
nodes, scalar payload lengths and key lengths, including repeated copies.
Use exact integers measured by bit length and fixed precision floats.

**Level-span bound.** If the span is $H$, there is a polynomial $p_P$
such that successful evaluations have expanded result size and abstract
evaluation work at most

$$
E_{\max(0,H-1)}(p_P(n)).
$$

Work counts source evaluation and dispatch events, including callback
invocations and loop visits. Count a primitive action as one event.
The argument also bounds the maximum size of a value encountered. This is
a data-complexity result for eager evaluation with the usual lazy branches.
It gives neither a quota for a particular input nor a bound on all reduction
strategies. Source size is fixed. Parser time, host stack limits, physical
sharing, machine instructions and wall time are outside the statement.

**Strictness.** For every $H\ge 2$, a fixed program of span $H$ attains
$E_{H-1}(m)$ leaves on inputs of size $\Theta(m)$. Consequently the classes
of JSON transformations definable with span at most $1,2,3,\ldots$ form a
strict ascending chain. Each lower bound separates the transformation
itself from *all* programs of smaller span by output size, independently
of how the output is computed. This does not identify every function
computable in a given time class with a NewfoundJSON program.

[Proof of the upper bound](PROOF.md) · [What changes with Range](RANGE.md)

**Verification status.** [Span.lean](Span.lean) proves that the interval
calculation gives the exact bounds of the syntax tree (`exact_bounds`)
and that caching agrees with explicitly linking every global reference
(`program_eq`). The tower bound, separation and classification with
`Range` are paper proofs. The existing [Lean cost checker](../output-size/)
provides separate quantitative guarantees for individual plans.

## Measuring the span

Start each root at 0. Use the [core rules](../../lean/NewfoundJSON.lean)
after desugaring `let` and arithmetic. An application raises the function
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
A = {$f: {$x: <$f> <$f> $x}};
B = <A> A;
C = <B> A;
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

From this directory with Python 3.10 or later, run

```sh
python3 span.py -e '<<Fold> {[$a,i]: [$a,$a]}> [0, INPUT]'
python3 span.py ../../examples/subtotals.nfj
python3 -m unittest test_span
python3 demo.py
# Optional, after building ../../native/nfj
python3 demo.py --native
# With Lean 4.19.0 and the modules built by ../../native/build.sh
python3 compare.py
```

The calculator uses the prototype parser and static checks. It does not
evaluate the source. The demo compares the entire output tree against an
independent construction and skips towers above 65,536 leaves.
`compare.py` checks the Lean proofs with `--trust=0` and compares
both implementations on the native corpus, examples, tower family
and a chain of 70 global applications. The Lean driver assumes a
statically valid source. Its correctness theorems start at the syntax tree.

Meyer and Ritchie's [LOOP hierarchy](https://www.cs.cornell.edu/courses/cs6110/2012sp/MeyerAndRitchie-67.pdf)
also uses syntax to bound computation. The two indices measure different
things. In particular the examples here have identical loop nesting.
