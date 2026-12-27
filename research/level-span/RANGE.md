# If we add Range

This is a mathematical extension of [the current language](README.md).
There is no `Range` primitive in the implementation examined here.
Suppose `<Range> n` returns the array $[0,\ldots,n-1]$ on a natural
number, with the empty array at zero. Treat it as an ordinary unary
primitive, known to return pure data. Assume exact natural-number
arithmetic, primitive recursive scalar operations on codes, and no
resource cutoffs. We compare total numerical functions of finite arity,
with input numbers provided as data, and use the same expanded span $H$.

Iteration can now depend on the **value** of a computed number. Even
at span 2 the following program builds a tower of twos of height `INPUT`.

```text
<<Fold> {[a,i]: <<Fold> {[b,j]: b+b}> [1, <Range> a]}> [1, <Range> INPUT]
```

The inner loop sends $a$ to $2^a$. Both folds have their result at level
zero. The array-arity argument in the [upper bound](PROOF.md) has ceased
to apply.

## Classification

Let $T_r$ be Gödel's System T restricted to recursion at result types of
order at most $r$, with

$$
o(\mathbb N)=0,\qquad o(A\to B)=\max(o(A)+1,o(B)).
$$

For the convention and its connection to fragments of arithmetic see
[Das, *A circular version of Gödel's T and its abstraction complexity*,
section 3.5](https://arxiv.org/abs/2012.14421).

**Claim.** For $r\ge0$, the total numerical functions definable at span
at most $r+2$ with `Range` are exactly the numerical functions of $T_r$.
This compares extensional numerical expressiveness. It does not compare
running times of the translations. The proof below is on paper.

At span 2 this gives the primitive recursive functions. At span 3 the
accumulator can itself be a numerical function. For example, define
$A_0(x)=x+1$ and $A_{i+1}(x)=A_i^{x+1}(1)$, writing powers for iteration.
Then the diagonal $n\mapsto A_n(n)$ is the Ackermann diagonal.

```text
SUCC := {x: x+1};
NEXT := {[$f,i]: {x: <<Fold> {[$a,j]: <$f> $a}> [1, <Range> (x+1)]}};
<<<Fold> NEXT> [SUCC, <Range> INPUT]> INPUT
```

The outer fold returns a function at level 1. The inner fold returns a
number at level 0. The use of `$f` in the inner call is back at level 1.

## From the language to the fragment

Expand global references with their individual shifts and translate
each fixed root with levels in $[0,r+2]$. Code finite syntax, keys and
values by numbers. The code records unevaluated bodies as well, so that
intensional equality does not require an equality test on functions.
At level $j$ use the type

$$
V_0=\mathbb N,\qquad
V_{j+1}=\mathbb N\times(\mathbb N\to V_j)
                  \times(\mathbb N\to V_j\to V_j).
$$

The first coordinate is the code, including a possible error tag.
At one level, arrays have arbitrary depth. Enumerate their non-array
leaves by paths in the code. The second coordinate indexes object fields
by leaf and field position. The third indexes callable actions by leaf,
including a separate action for a fallback. Use fixed defaults for
invalid positions. These types have order $j$ at $V_j$, since product
order is the maximum of the component orders. Products do not raise the
recursion bound. For instance all types of order at most $j$ are
retracts of $D_j$ with $D_0=\mathbb N$ and $D_{j+1}=D_j\to D_j$.
Use numerical pairing at zero and pair functions pointwise above zero.
For arrows, bundle all arguments through their retractions into a tuple
at $D_{j-1}$, and inject the numerical result into $D_{j-1}$ by
constant functions. Projection applies the constants to fixed defaults.
This gives retractions by induction on order and product structure.

Translate expressions in an environment of represented values. Record
the finite syntax with captures substituted by their codes. The semantic
components are constructed as follows.

* The table for a lambda invokes the translation of its body on the
  argument after pattern binding. Tuple binding restricts leaf tables
  by code paths. For a low parameter test pure data on its code and
  reconstruct the field and lookup tables at each needed level. This is
  an induction on the fixed level in the compiler. At zero the code
  suffices since no call or field selection can use a level-zero callee.
* Arrays concatenate or restrict tables using primitive recursive changes
  of indices. A field projection uses the field table. A fallback uses
  the stored action. For a merge, the choice of retained fields and
  provenance of their descendants is primitive recursive on codes.
  Rebuild record tables one level down where needed. Lazy primitives
  inspect their tags and evaluate only the required subterms.
  `Keys` removes repeated names in the coded field list. `Join`
  interleaves copies of the coded separator with the coded strings.
  Both computations are primitive recursive and return pure data.
* Application invokes the appropriate action. `Range` constructs codes
  by numerical recursion and its result is pure. For `Fold` at level
  $j+2$, store the action of the partial application at $j+1$.
  Given the pair of seed and array, recurse on its coded length with
  accumulator in $V_j$. The step calls the already represented callback
  on the pair of current state and selected entry. `Map` builds the
  output prefix in the same $V_j$ by concatenating tables. If the
  iterator occurs too low for full application, store only the
  observable code or partial action as appropriate.

There is no evaluation of a quoted program in this construction.
Translation is by structural recursion in the compiler. In the generated
term, the only recursions beyond numerical operations on codes are at
types $V_j$ for which $j+2\le r+2$. In particular no recursion over the
whole type of the environment is needed.

For correctness relate a value to its code and tables, requiring correct
fields and correct action on every represented argument whenever the
source call succeeds. This relation descends in level. Induction on the
fixed syntax proves the relation in every related environment. The
lambda case uses the body induction hypothesis, application the action
clause, and each iterator uses induction on the length of its processed
prefix. Restricting to total numerical programs makes the arbitrary
error defaults irrelevant. This proves the upper inclusion in $T_r$.

## From the fragment to the language

Naively counting every curried arrow as another level loses the result.
For example $\mathbb N\to\mathbb N\to\mathbb N$ has order one. A single
function taking a pair represents it at level one.

Work in long beta-normal, eta-expanded form, treating the recursors as
constants during normalisation. Apply the numerical program to its free
ground inputs first. In this form a ground expression has a fully
applied head. At recursion heads group the number $t$, seed $z$ and step
$\lambda i.\lambda a.s$ as $R_A(t,z;i,a.s)$, followed by whatever
arguments take $A$ to ground. This syntax has no exposed higher-order
combinators to translate. Apart from the two step binders just grouped,
the needed types are the result types $A$ of recursors and their subtypes,
and the ground type. Indeed a variable head requires its argument
subtypes, and a recursion head requires $t$ at ground, $z,s$ at $A$,
and the arguments of $A$. Thus all those types have order at most $r$.

Write $\uparrow_b^p e$ for wrapping a level-$b$ expression in $p-b$
constant lambdas with unused fresh high binders. Write $\downarrow_p^b e$
for applying a level-$p$ expression to zero $p-b$ times. Projection
after wrapping implements the identity on the represented values.

Represent a term of type $A$ at level $j=o(A)$. Ground terms represent
numbers directly. For a positive-order type write

$$
A=A_1\to\cdots\to A_k\to\mathbb N,\qquad b_i=o(A_i)\le j-1.
$$

Represent a function by one lambda taking a tuple of $k$ high
parameters at level $j-1$. In its body represent the $i$th argument
by projecting its parameter down to $b_i$. Wrap the ground body back
up to $j-1$. To observe a function $F$ at arguments $u_i$, use

$$
\operatorname{obs}_A(F;\vec u)=
\downarrow_{j-1}^0
\left(F\,[\uparrow_{b_1}^{j-1}u_1,\ldots,
           \uparrow_{b_k}^{j-1}u_k]\right).
$$

At ground type use $\operatorname{obs}_{\mathbb N}(F;())=F$. The
representation relation for functions asks that this observation
give the intended number on all represented arguments. Projection
after wrapping proves the lambda and variable cases by substitution.

Finally translate a recursion head applied to arguments $\vec u$.
Write hats for translations and choose fresh names. At **level zero**
bind a low variable $k$ to $\widehat t+0$. In that scope form

$$
\operatorname{obs}_A\left(
    \operatorname{fold}\bigl(\lambda[a,i].\widehat s,
                     [\widehat z,\operatorname{range}(k)]\bigr);
    \widehat{\vec u}\right).
$$

Use a high binder for $a$ and a low binder for the numerical index $i$.
The notation for the fold means `<<Fold> step> [seed, items]`. The
addition of zero certifies the count as numerical to the conservative
purity checker. The low name makes it available at level $j$ even if
the original expression for the count depended on higher-order inputs.
The whole observation is ground, so the count binding only needs
levels 0 and 1.

The seed, accumulator, step body and result of this fold are at $j$.
The callback and `Range` are at $j+1$, and `Fold` at $j+2\le r+2$.
All projections and wrappings stay between zero and the order of
the represented type. By induction on the number of processed indices,
the accumulator represents the corresponding System T recursion value.
The induction starts with the translated seed and uses the syntax
induction hypothesis for the step in the extended environment. Observing
the final value proves the ground case for this head. This completes
the reverse inclusion with the stated span.
