# Cost of the evaluator’s primitives

Consider the multiplication `81 * 9`. The earlier proof bounds the sizes of the operands. The new proof follows [a binary multiplication algorithm](Ripple.lean) one bit of the multiplier at a time. Each step shifts the partial product and runs a carry chain of twice the operand width. For two $w$-bit magnitudes Lean proves that the result is the ordinary product and that the algorithm takes exactly $1+w(2w+2)$ steps in this model.

## The theorem

[Carry.Work.degree_bound](DegreeWork.lean) applies to requests accepted by the [checked interpreter](README.md#run-it). Fix a duplication depth $d$ and a total cost function for formatting a rounded floating-point number. There is a constant $K_d$ such that every accepted request at depth $d$ satisfies

$$
T_{\mathrm{evaluation}}+T_{\mathrm{rendering}}
  \le K_d (p+1)^{89+36d}.
$$

Here $p$ is [parsedSize](SizeLimit.lean), the sum of constructor counts and UTF-8 payload sizes in the native parse, including definition names. The constant can depend on the formatter cost. It is independent of the program, the certificate, the result and the choice of compact or pretty output. This is a loose upper bound. A runtime error retains the evaluation work through the failing operation and skips rendering a value.

The theorem identifies the native parse and the exact result of both `Native.evalText` and `Native.process`. [Carry.Work.primitive_transfer](PolynomialWork.lean) also establishes agreement with `Bridge.scalarEval` on the recorded application operands. [Carry.Work.evaluation_and_rendering](PrintedWork.lean) gives a polynomial in parsed size using the unexpanded cost formulas.

For two trees already known to correspond, [native_primitives](PrimitiveCost.lean) takes `Aligned ds x e` and `Depth.check e d ev = true`. Its bound uses the native parsed size and the size of the aligned input. The executable check establishes the extra size inequality needed to use the native size alone.

## What is counted

[The schedule](PrimitiveCost.lean) adds a pass over the definitions to a sum over the evaluator trace and the successful result, if any. Each strict dispatch records the evaluated function and argument together. This matters when the source contains a small expression that evaluates to a large integer. The schedule is independent of the certificate and the claimed depth.

The model counts traversals, list construction, character comparisons and fixed-size binary digit operations. A pointer to an existing value can be reused. Size bounds unfold shared subtrees. For fixed interpreter branches the model reserves 100 full scans per event for tag tests, recognition, iteration and rebuilding. This constant is a modelling choice. Lean proves the polynomial bound for the stated charges. It charges the additional recursive work separately. This is a conservative schedule, and it can charge both alternatives when the interpreter takes only one.

| Operation | Proof and counting rule |
|---|---|
| Cache and linking | [LinkWork](LinkWork.lean) follows `linkLoop`, including the reversed cell prefix. Lookup scans saved names. The driver charges every definition even if evaluation stops early. |
| Patterns and substitution | [ScopeWork](ScopeWork.lean) and [BindWork](BindWork.lean) account for name collection, shadowing, scope checks, tuple-list concatenation and substitution. A failed match still pays for its attempted bindings. |
| Lookup and update | [DictWork](DictWork.lean) charges a full scan for last-key lookup and the scanned prefix for a write. The dictionary invariant reconciles last-key lookup with first-match replacement. |
| Recursive merge | [MergeWork](MergeWork.lean) proves that the counted result is `deepMerge`. Replacing an existing field removes its old weight. A recursive collision consumes a distinct part of the incoming subtree. This bounds the work independently of the recursion index. |
| Object equality | [CompareWork](CompareWork.lean) proves the canonical result and its size. [SortWork](SortWork.lean) counts splitting and comparisons following the source equations for merge sort. [TextWork](TextWork.lean) bounds lexicographic comparison by the number of Unicode characters and hence by the UTF-8 length. |
| Numeric input | [ReadWork](ReadWork.lean) follows the signed integer reader. [DecimalLoop](DecimalLoop.lean) proves equality with the floating-point reader’s character loop and bounds the accumulators. [FloatWork](FloatWork.lean) covers the tests before exponentiation. |
| Arithmetic | [Ripple](Ripple.lean), [Divide](Divide.lean) and [SignedWork](SignedWork.lean) prove correctness and step counts for carry, borrow, signed arithmetic, shifts, long division and decimal powers. [Rounding](Rounding.lean) relates the counted rounding algorithm to `Num.binary`. |
| Scalar results | [DigitsWork](DigitsWork.lean) proves the decimal output recursion against `Nat.toDigitsCore`. [NumericWork](NumericWork.lean) and [ScalarWork](ScalarWork.lean) charge the cross products, mixed conversions and candidate results. [OutputWork](OutputWork.lean) uses the values returned by the counted products and string comparisons. It proves equality with `Num.calculate` and `scalarEval`, including the order in which errors are reported. |

### Large decimal exponents

The token `1e99999999999999999999999` contains few characters but denotes a huge scale. Bounding the bit length of the exponent alone would be insufficient. [scaling](DecimalLoop.lean) shows that whenever the native reader actually constructs a power of ten, the positive exponent is at most 309 and the magnitude of a negative exponent is at most the input’s UTF-8 length plus 325. The earlier branches handle zero, underflow and overflow. [powTen_ok](Divide.lean) bounds the repeated multiplications that remain.

The float formatter has a separate argument. It only receives values from a [finite image](FloatRange.lean). Every fixed total cost function of that rounded value therefore has a uniform maximum. The theorem quantifies over the cost function and proves existence of this constant. It does not estimate its practical value.

## Rendering a value

A bound on the number of output bytes alone could miss repeated copying. [BufferWork](BufferWork.lean) charges each concatenation one step plus the full byte length of both operands. Every intermediate buffer fits within the final one. The charge for a sequence of joins is therefore at most the number of operations times one plus the final byte length. The same proof covers Unicode escapes, including a pair of surrogate escapes for one non-BMP character. A fixed-size hexadecimal fragment costs one unit before concatenation.

[RenderWork](RenderWork.lean) proves equality with `Native.render` for arbitrary initial buffers and layout flags. With $D$ the bound on value size, the renderer starting from an empty buffer uses at most $1+(100+10D)D$ operations. The [byte bound](Print.lean) is $(48+4D)D$. Including a scan to decide whether the value can be pretty-printed, the [rendering charge](PrintedWork.lean) is at most

$$
D+\big(1+(100+10D)D\big)\big(1+(48+4D)D\big).
$$

## Where the exponent comes from

Write $n=8(p+1)$, and take $C$ and $D$ from [the trace and byte bounds](README.md#the-bounds). With $F$ the bound on the cost of formatting a rounded float, [the evaluation bound](PrimitiveCost.lean) is

$$
(\operatorname{linkPrice}(p)+2)p+1
 +(C+1)\operatorname{eventPrice}(F,D).
$$

[fixed_depth](PolynomialWork.lean) proves that this expression is built from constants, the input variable, addition, multiplication and powers with constant exponent. [DegreeWork](DegreeWork.lean) proves the following upper bounds on growth. Its proof generator builds terms from the rules for addition, multiplication and powers. Lean checks the resulting proofs.

| Quantity | Exponent | Size variable |
|---|---:|---|
| Linking and cache setup | $3$ | $p+1$ |
| Evaluator events plus one | $9+4d$ | $p+1$ |
| Maximum token width $W$ | $15+6d$ | $p+1$ |
| Individual term size $D$ | $20+8d$ | $p+1$ |
| One event, or the complete rendering | $4$ | $D+1$ |

Multiplying the event count by the cost per event gives $(9+4d)+4(20+8d)=89+36d$. The other summands fit within this bound. The proof makes no claim of optimality.

## Boundary of the result

The instrumented evaluator is generated from the repository’s Lean engine. Its [erasure theorem](NativeBound.lean) proves equality of values and errors. The primitive schedule follows the named source algorithms and uses equivalent binary implementations for operations that Lean normally delegates to the runtime. The proof treats a single bit-stack operation, such as reading or dropping the low bit, as one step. It does not assume that dividing a runtime bigint by two takes constant time.

The theorem bounds the explicit source charges. It does not certify the generated C code, the runtime’s bigint or string routines, memory management, compiler rewrites or wall-clock time. [The front-end theorem](FRONTEND.md) adds NewfoundJSON parsing and duplication-depth checking. [The source-only theorem](GENERATION.md) also covers generation by the Lean producer. Decoding the outer JSON, the separate ordinary static checks and writing the answer to an output device remain outside the bound.

Run `bash verify.sh` from this directory with Lean 4.19.0. The [primitive tests](PrimitiveTests.lean) and [renderer tests](RenderTests.lean) exercise the algorithms separately from the proofs. The [build log](VERIFY.txt) includes the axiom reports.
