# Parsing and checking a duplication-depth certificate

A one-literal program can have a certificate with a million unused rows. The verifier must still inspect those rows. [Padding](Padding.lean) proves this for arbitrarily large **accepted** certificates at depth zero. There is no uniform bound on checking work for arbitrary supplied certificates in the program size alone. The [Lean generator](GENERATION.md) produces certificates of polynomial size at fixed depth.

The input to the native checker consists of the NewfoundJSON source text and a decoded proposal. Write $s$ for the UTF-8 byte length of the text, $c$ for the size of the proposed syntax tree, depth and evidence, and $N$ for their combined size including the key table. [FrontBill](FrontBill.lean) defines these measures. Each occurrence is counted. Integers contribute their binary lengths, including site identifiers, widths, bit annotations and signed history entries. A large numeric value cannot serve as a large input size just by being written in a small number of digits.

## Results

| Operation | Upper bound in the source model | Lean result |
|---|---:|---|
| Lexer and grammar | $O(s+1)$ | [syntax_linear](FrontBill.lean) |
| Grammar moves and bounded-length decimal floats | $O(s+1)$ | [bounded_decimal_linear](FrontBill.lean) |
| Grammar moves and unrestricted decimal floats | $O((s+1)^2)$ | [parse_time and parse_order](FrontBill.lean) |
| Depth checking on a named tree and evidence | $O((c+1)^{10})$ | [checker_polynomial and check_order](FrontCheck.lean) |
| Parsing, matching the two trees and checking evidence | $O((N+1)^{11})$ | [front_end](GateTime.lean) |
| These charges plus evaluation and rendering, for an accepted request of depth $d$ | $O((N+1)^{89+36d})$ | [combined_bound](WholeCost.lean) |

The first five bounds include failures and require no fixed depth. The final bound covers both language errors and successful results on accepted requests. As in the [primitive theorem](PRIMITIVES.md), the constant may depend on the fixed cost function for rendering rounded floats. All exponents are conservative upper bounds.

## Why the original checker needed a change

Consider the patterns `x`, `[x]`, `[[x]]` and so on. A proposed table can say that the sole child of an array has two identical possible tags, each pointing back to that same array. Both alternatives pass. The old recursive check visits the suffix twice at each level. [Branching](Branching.lean) gives a fixed table, proves acceptance at depth zero for every nesting $m$, and proves that the recursive expansion visits $2^m$ leaves for a pattern of size $1+3m$.

[PatternAudit](../PatternAudit.lean) instead collects the possible rows for each tuple in one pass through a fixed pool of tags. A tag is kept when some incoming port permits it. Repeated paths cannot grow the pool. [GroupTime](GroupTime.lean) bounds this traversal, including rejected patterns. The regression test at nesting 48 uses 1,565 query steps.

There is another issue with widths. A proposed array width $w$ can have only a few digits yet make construction of `List.range w` very expensive. [Queries](../Queries.lean) checks an array against the length of the actual list of keys. For a `Map` with a possible callback, every index below $w$ has to be in the certificate's key list. Lean proves that $w$ cannot then exceed the length of that list. The empty-callback case remains vacuous, and iteration uses the smaller of the width and the supplied list length. `Filter` and `Fold` check the width against that length before constructing any position ranges. [CheckTime](CheckTime.lean) bounds the additional queries.

[Depth.Fast.verify_eq](../Audit.lean) proves equality with the original verification decision for every source, depth and evidence table, including malformed proposals. [Depth.check](../Named.lean) calls this implementation. The depth rules and the earlier soundness theorem are unchanged. The proof does not require the Python producer to eliminate repeated entries.

## How the work is counted

**Parsing.** A long integer token stays as text until evaluation. Only a numeric token containing a decimal point or an exponent needs floating-point conversion during parsing. If those tokens have UTF-8 lengths $\ell_i$, [per_literal](TokenTime.lean) proves the more informative bound

$$
O\left(1+s+\sum_i (1+\ell_i)^2\right).
$$

The combined charge for grammar moves and decimal conversion is linear when all float tokens have bounded length. There is no bound on the lengths of strings, identifiers or integer literals in this linear result. With unrestricted floating-point tokens the sum is at most quadratic because the total token volume is linear.

The [lexer](../../../native/Lexer.lean) accumulates characters in reverse and reverses a word only when flushing it. [ScanTime](ScanTime.lean) pays for those reversals and proves that the sum of token bytes plus token count is at most $8s$. [TokenTime](TokenTime.lean) proves that replacing the earlier forward buffer preserves the token stream and the whole parse, including errors.

The [parser](../../../native/Parser.lean) uses a stack of grammar tasks. A shift adds tasks of total weight at most 24. An expansion strictly decreases the pending weight. [ParseTime](ParseTime.lean) proves that $25t+7$ steps suffice for $t$ tokens. Each shift consumes the byte allowance of its own token. [StackTime](StackTime.lean) bounds the growth of the partially constructed tree at each step. A block can write several names inside a chain of loops. Each surrounding loop can repeat all those names in its generated pattern and tuple. The proof tracks pending target names separately and bounds the expanded tree by $O((s+1)^2)$.

The grammar charge counts transitions. It covers consumed token bytes and the final reversal of definitions. It does not count individual list operations inside a transition, including tuple lookahead, write-set membership and copying during block expansion. The linear bound on transitions alone gives no linear-time claim for those operations.

[Decimal accumulation](DigitsWork.lean) and [powers of ten](Divide.lean) multiply by the four-bit constant ten. The counted binary algorithm uses four shift-and-add iterations for each such multiplication. [FloatWork](FloatWork.lean) bounds the remaining scaling and rounding operations. The quadratic allowance is specific to this exact conversion algorithm. It is an upper bound, with no lower bound claimed.

**Checking.** [Preparation](Preparation.lean) accounts for name resolution, position lists, duplicate tests, pattern binding, capture lists and reconstruction of nested code. [FrontSize](FrontSize.lean) bounds the number of constructors of that code without charging an integer annotation by its value. [CheckTime](CheckTime.lean) bounds the actual query counts of the new verifier for all copy, merge, call and root obligations. The count includes both sides of a conjunction. A binder pays for the length of its own use list. Loop bounds for evidence use the number of supplied rows and tags. Only the code traversal needs the larger bound for the lowered syntax. The upper bound allows a scan of the association list and full comparison of a name or history on every row.

**Matching and composition.** [MatchTime](MatchTime.lean) traverses the candidate pairs that the native matcher may visit, including children it can skip on early failure. The model charges for scopes, keys, binder tests and code comparison at each such visit. [GateTime](GateTime.lean) identifies the resulting decision with the checked interpreter's path. [WholeCost](WholeCost.lean) charges the linking pass against the quadratic parsed-size bound. It applies the [evaluation and rendering bound](DegreeWork.lean) of degree $89+36d$ directly to the source-length allowance checked by the gate.

## Scope and reproduction

These are bounds for explicit source charges. The scan allowances and costs of fixed operations are modelling choices. Lean does not derive instruction counts for compiled code. The bounds start with the source text and a decoded proposal. They exclude decoding the outer JSON transport, producing the certificate in Python, the separate ordinary stratification and finitary checks, runtime allocation, compilation and I/O.

The lexer refinement is proved against the immediately preceding stack-parser release. Agreement with the older partial parser is tested empirically. The certificate checker has a universal decision-equivalence proof.

From this directory run

```sh
bash verify.sh --keep
```

[FrontTests](FrontTests.lean) exercises valid and malformed programs, nested patterns, empty premises, large widths and padding. [VERIFY.txt](VERIFY.txt) records the checks. To compare syntax trees and lexer outcomes with the previous release, pass a trusted copy of the previous native parser with its adjacent lexer, if any to the differential test.

```sh
python3 compare_parsers.py /path/to/previous/native/Parser.lean
```

It compares acceptances, rejections and successful results. Error wording may change.
