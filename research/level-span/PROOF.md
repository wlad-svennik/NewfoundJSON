# Upper bound for a fixed transformation

[Statement and separating programs](README.md) · [The extension with Range](RANGE.md)

First bound every array's **arity**. Then use that bound to translate the
program into a simply typed expression over addition. At the highest type
level only a fixed number of substitutions are needed, even as the input
grows. Each remaining level contributes at most one exponential.

The argument below applies to ordinary expressions **between** global
flattenings. [SafeFlatten.lean](SafeFlatten.lean) uses it at each prefix
with every width parameter at least the current bound. For a marked
declaration, evaluating at the smallest such parameter $M$ bounds the
new length by $M^2$. Evaluating the same estimate at each parameter
above $M^2$ validates the stored elements there, including their
higher-order behaviour. This avoids any assumption that a closure's
bound is monotone in the width parameter. A fixed number of squarings
still gives a polynomial inside the same tower. See [global
Flatten](README.md#global-flatten) for the sharp bound and the connection
to the executable.

## Lean proof guide

The key correspondence with simply typed lambda calculus is visible in
[Ranks.lean](Ranks.lean). Starting from $D_0=\mathbb N$, a cost at level
$j+1$ has type $D_j\to D_j$. For example, squaring a function changes a
bound for $f$ into one for $f\circ f$. Iterating this operation $m$ times
changes one use into $2^m$ uses. [Square.lean](Square.lean) proves this
for actual NewfoundJSON closures. The simple types belong to the **bounds**.
The source program has only its ordinary stratification checks and the
[syntax condition](README.md#what-lean-checks).

The following sections give the paper argument. There are three useful
differences in the formalisation.

* [Potential.lean](Potential.lean) uses all endofunctions with a pointwise
  order. The application estimate pays for $F(A)$ and $F(0)$ separately,
  avoiding a monotonicity assumption on arbitrary functions. The formal
  resource conclusions concern result size and event count. The discussion
  of maximum intermediate value size below is on paper.
* [Compose.lean](Compose.lean) uses a common bound `iterB` for `Map`, `Filter` and
  `Fold`. The proof of `paid_iter` binds the preceding state once. An
  iterator at level $j+2$ repeats applications at level $j+1$, strictly
  below the ceiling. [Fundamental.lean](Fundamental.lean) assembles the
  estimates by induction on checked syntax, including rebased globals.
* In [Ranks.lean](Ranks.lean), `B` charges a product for applications at
  the highest rank. Ordinary lower applications have additive weight.
  [`Paid`](Polynomial.lean) requires this weight to be polynomial in
  input size. `B.lower` eliminates the highest rank by substitution.
  For closed ground estimates this first pass stays within the weight.
  At each subsequent rank `Lin.weight` costs at most one exponential.
  This is where the $H-1$ in [`span_upper`](Hierarchy.lean) comes from.

## 1. Model and arity invariant

Fix the source and consider a successful evaluation on data of size $n$.
Take the [named call rules](../../native/Correspondence.lean) as a guide.
Count evaluation and dispatch events, including one per cell and loop
iteration. Scalar operations, object search, merge, pattern matching and
`Join` each cost one primitive event. `Keys` costs one dispatch and one
event for each emitted string. Count value size on trees, including the
syntax inside closures and the UTF-8 byte lengths of field names,
literal tags and scalar payloads. Equivalently
one can use closures paired with their captured values, accounting for
each occurrence of a capture when measuring the substituted syntax.

Use expansion to assign levels to globals, and shift each root's
minimum level to zero. Include a separate root for each eager definition.
In the cost translation, treat each global occurrence as a capture whose
bound is the translation of its defining expression with the levels
shifted to that use. Count the input parameter as a capture too. This
accounts for a large precomputed value linked inside a lambda even if
the lambda is never called. Visiting a global can be charged the entire
bound for its right-hand side plus a visit to the cached value. The
definitions are acyclic and pure, so induction along the definitions
justifies this convention. The number of substitutions of such bounds
in the translation is fixed by the source, independently of the input.

Let $L$ count occurrences of field names in the fixed source, including
eager definitions and lambda bodies. Take $M$ to be the maximum of
$2$, $n+L$ and all source array arities. Every individual array encountered
has length at most $M$.

* An array literal fixes its arity. Substitution replaces entries and
  never splices them into their parent.
* Pattern matching and lookup select existing values. A merge may
  combine object fields but never concatenates arrays. Object field
  lists are internal and cannot be used as arrays.
* `Keys` returns each explicit name at most once. The input contributes
  at most $n$ names, even counting empty names because each field costs
  a cell. Substitution and [recursive merge](KeyMerge.lean) preserve
  this supply of names. A fallback contributes no extra entries, and
  `Join` produces a string without creating a field.
* `Map` preserves the length. `Filter` can only delete entries. `Fold` starts with an existing seed and
  passes a pair to its step. The step itself obeys the same invariant.

[KeySupport.lean](KeySupport.lean) proves this name invariant by induction
over evaluation, including intermediate calls. [Upper.lean](Upper.lean)
extends the invariant across definitions. It turns every counted execution
into one with each enumeration bounded by $M$, preserving the result and
event count. The subsequent estimates use this property only internally.

The array bound follows by induction over the evaluation tree. It applies
to arrays inside values, even inside closures. A tree of $2^{2^m}$ leaves
can obey the invariant with every output arity at most two. Both `Range`
and [unrestricted array concatenation](README.md#why-unrestricted-array-concatenation-changes-the-bound)
would break it.

## 2. A language for upper bounds

Use levels of monotone functions

$$
D_0=\mathbb N,\qquad D_{j+1}=[D_j\longrightarrow D_j]_{\rm mon}.
$$

Order and addition are pointwise. Write $K_j(c)$ for the constant
embedding of a number $c$ and $0_j=K_j(0)$. Read a number from a bound
by $q_0(a)=a$ and $q_{j+1}(F)=q_j(F(0_j))$. Thus $q_j(K_j(c))=c$ and
$q_{j+1}(F)\le q_j(F(X))$ for every $X$.

The syntax for these bounds has variables, application, abstraction,
ground constants 0 and 1, and a binary **ground** sum node. An abstraction
over $D_j$ has body in $D_j$ and lives in $D_{j+1}$. All operations just
described are abbreviations in this syntax. For example at positive
level, $F+G$ expands to $\lambda x.(F(x)+G(x))$. The two summands occur
once each. A fixed integer multiplier means repeated addition.

Say that $A\in D_j$ bounds a value $v$ under the arity invariant if

1. $|v|\le q_j(A)$ and the same bound $A$ works for each component of an
   array, recursively through arrays at this level.
2. When $j>0$, every field of an object is bounded at level $j-1$ by
   $A(0_{j-1})$. For an object with a fallback, bound the fallback
   function separately by $A$ as well, including calls that would have
   been masked by a key in the original object.
3. When $j>0$, for every argument bounded by $X\in D_{j-1}$, every
   successful call of $v$ on that argument within the enumeration
   bound has result bounded by $A(X)$.
   Its dispatch and all work underneath, and the largest value produced
   there, are bounded numerically by $q_{j-1}(A(X))$. The argument and
   callee have already been evaluated.

This definition descends by level for calls and fields, and by tree
structure at the same level. At zero the size bound suffices. All clauses
persist on increasing the bound. A finitary JSON value of size $s$ is
bounded at any level $j$ by $K_j(c+s)$ for a fixed constant $c$. Its only
possible successful calls are lookups of smaller data. This explains why
a low variable can safely change levels.

For an expression require its bound also to pay numerically for the
work of evaluating the expression and the maximum size of a value in
that evaluation, on success. Failure in an unused branch creates no
obligation for its result.

## 3. Constructing the bounds

Translate a subexpression at level $j$ to a bound in $D_j$ with one
bound variable for each enclosing parameter at its binding level. The
induction hypothesis quantifies over all environments of bounded values.
We may add a fixed number of copies of any numerical charge lifted by
$K_j$ to pay for a fixed number of visits. All coefficients below depend
only on the fixed syntax and the convention for counting events.

* **Data and variables.** Use $K_j(c(1+n))$ for the input, with $n$
  written as a sum of ones. Literals have fixed cost. For a high variable
  with bound $X$ use $X$ plus a lifted charge $c(1+q_j(X))$. For a low
  variable bound at $i$ use $K_j(c(1+q_i(X)))$. These charges cover
  revisiting a substituted value. Evaluating a value again traverses at
  most a constant number of nodes per node of its tree. Lambda bodies
  remain suspended and a partial built-in only reconstructs its partial
  application.
* **Arrays.** Add the entry bounds at the same level and a constant
  accounting for the source spine. The sum pays for all the entries
  together and dominates each individually.
* **Abstraction.** For a lambda at $j+1$ use $\lambda X.B(X)$ where $B$
  bounds the body at $j$. Give each component of its pattern the bound
  $X$. For low binders use the data conversion just given. Add inside
  the lambda a lifted charge for dispatch, visiting the argument and
  storing the closure. The latter needs at most a fixed constant times
  one plus the sum of the sizes of its captures, counting occurrences.
  This charge is present even at $X=0_j$, which pays for producing the
  closure without calling it. Body work is paid on each call.
* **Objects.** For field bounds $A_i$ at $j$ use the constant function
  $\lambda X.\sum_i A_i$ at $j+1$, plus the fallback lambda bound if
  present and a fixed overhead. This pays both for evaluating the fields
  and for any selected field or invoked fallback. The empty sum is zero.
* **Application.** Given $F$ at $j+1$ and $A$ at $j$, use $F(A)$ plus a
  lift of $c(1+q_{j+1}(F)+q_j(A))$. This pays for evaluating both
  operands and then invoking the function. For a lazy primitive the
  bound on the argument array is the sum of the entry expressions,
  so it pays for the demanded expressions even if an unused expression
  would fail. The test and both alternatives can be bounded together
  without reducing the unused one.
* **Scalar operations, selection and merge.** On an argument bound $A$
  a fixed multiple of $A+K_j(1)$ suffices. Integer addition and
  multiplication have at most additive bit-length growth, comparison
  returns a Boolean and floats have bounded output size. A selected
  entry already has bound $A$. The [merge algorithm](../../native/Objects.lean)
  keeps or discards fields, recurses on colliding objects and inherits a
  fallback. It copies no source field into two output positions. Hence
  the result has size bounded by the combined input sizes plus fixed
  framing. For the field clause, descend through the merged records.
  At depth $d$ the contributing fields have the bound obtained by
  applying $A$ to $d$ successive zeroes. Each surviving field is either
  selected or assembled from disjoint parts of the two input trees
  there. A combined plain object can only project such a field. A
  surviving fallback already has the required action bound. This also
  handles duplicate keys since overwriting discards the old entry.
* **Keys.** Each name in the output occurs in a separate input field.
  The output contains at most the original name bytes, plus five units
  per name for a string tag, literal node and array cell, and a final
  terminator. Both the expanded size and the event count are at most
  $5q_j(A)+1$.
* **Join.** The string array has at most $M$ members. The output contains
  their bytes and at most $M$ copies of the separator. With the literal
  tag and node, this costs at most $(M+1)q_j(A)+4$ units, even for a
  computed separator. [Strings.lean](Strings.lean) proves both size
  estimates. [Builtin.lean](Builtin.lean) constructs the input-dependent
  multiplier by repeating a ground addition. The term being repeated
  reads the argument **variable** of the built-in's bound. Its type level
  is at most $j$, strictly below the built-in's $j+1$.

For the curried iterators the following construction controls both the
numerical bound and the **syntax size** needed to express it. Suppose the
iterator is at level $j+2$. Bind the callback bound $F$ at $j+1$ and the
input bound $A$ at $j$. Put

$$
C=K_j(c(1+q_{j+1}(F)+q_j(A))),\qquad T_0=C+A,
$$

$$
L=\lambda T.\ T+C+F(T+A+K_j(c)).
$$

Use $\lambda F.\lambda A.L^M(T_0)$ with a fixed additional constant
for the built-in. The power denotes $M$ nested applications of the
displayed lambda, with the previous term appearing **once as an
argument**. The occurrence of $T$ that keeps the previous bound and the
one passed into $F$ are occurrences of a variable.

For a filter, apply the map argument to the array of predicate calls.
The result itself is a sublist of the original argument. Induction on
the sublist proof gives the same bound for the retained array, including
its arity, expanded size and the behaviour of any functions it contains.
The initial value of `iterB` dominates the argument bound. Monotonicity
in the iteration count therefore suffices for both the results and the
work of testing every item. See `partial_filter` in [Builtin.lean](Builtin.lean).

For a fold, $A$ bounds the seed and each item. If $T$ covers the
accumulator and work so far, $T+A+K_j(c)$ bounds the new pair. The call
clause gives the next accumulator and its invocation cost. The summand
$C$ pays for administrative visits to the callback and the current item.
The accumulator is passed as a value. Equivalently, in the left-associated
expansion its preceding expression is evaluated just once. For a map,
$T$ covers the output prefix, and the argument of $F$ dominates any next
item. Adding the callback bound covers appending that result and paying
for it. In either case $L(T)\ge T$, so using the maximum possible length
also bounds shorter and empty arrays. Evaluating the bound at zero input
pays for storing the partial application, including its callback.

At level one `Fold`, `Filter` and `Map` can only build a partial application
at zero. There a linear size bound on the partial value suffices. At
zero the bare primitive is just a constant. These cases avoid silently
assuming a level below the chosen floor.

## 4. Where the exponent count comes from

Apply $q$ to the final bound for each root and sum the answers. We have
a closed ground term with the following properties.

* Its types have levels at most $H$.
* Its syntax has size polynomial in $n$. The iterator template uses
  $M$ copies of $L$. The separator estimate uses $O(M)$ copies of a
  ground read. The actual callback and array expressions stay outside
  these repeated terms.
* The number of beta redexes of rank $H$ is bounded by a constant
  depending only on the source. Rank is the level of the applied
  abstraction. In a template the repeated term $L$ has level $j+1$,
  strictly below the iterator's $j+2$. Its internal operations have
  level at most $j+1$ as well. The repeated reads in the separator
  estimate are also below the ceiling. Input size itself is represented
  by a sum of ones at ground level.

Here is the rank-elimination argument in full. Process ranks from $H$
down to 1. At rank $r$, first clean the children of a node recursively.
At a redex of this rank substitute the cleaned argument into the cleaned
body, avoiding capture. A substitution can expose a new application of
the substituted variable, or return a lambda to an enclosing application.
In both cases the newly exposed function has level $r-1$, since both
domain and result of a rank-$r$ function have that level. Thus no redex
of rank at least $r$ has to be cleaned again. Lower-rank redexes wait
for a later pass.

For a tree of size $s$, one pass leaves size at most $2^{O(s)}$.
To see this, use $1+\text{size}$ for the size measure. At a substitution
it is at most the product of the measures of the cleaned body and
argument. At a retained node add the child sizes plus one. Induction
bounds the logarithm of the measure by a constant times the original
number of nodes. At the **top** rank there is a sharper bound. Only
constantly many contractions take place because children are cleaned
first. Even squaring the current size at each contraction leaves a
polynomial in $n$.

There are at most $H-1$ more passes. At rank zero the closed normal
form consists only of sums of zeroes and ones, so its numerical value
is at most its tree size. This proves the claimed bound, including the
polynomial cases $H=0,1$. The argument normalises a typed expression
for a bound. It does not assume a particular reduction length for the
original untyped program.

For background on the related degree argument in simply typed lambda
calculus see the appendix of [Asperti and Lévy, *The cost of usage
in the lambda-calculus*](https://www.cs.unibo.it/~asperti/PAPERS/usage.pdf).
The arity invariant, the translation and the fixed top-rank observation
are needed here to obtain the stated offset.
