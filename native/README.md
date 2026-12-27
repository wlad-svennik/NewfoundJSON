# NewfoundJSON native

NewfoundJSON compiles to a standalone executable from Lean 4.19.0. The [Python prototype](../NewfoundJSON.py) remains available for comparison and sandbox mode.

## Try it

From the `native` directory, use Bash with Lean 4.19.0 and `leanc` on your path.

```sh
./build.sh
./nfj --pretty ../examples/failover.nfj
./nfj --pretty ../examples/failover.nfjt
./nfj --check-only ../examples/fibonacci.nfjt
./nfj --pretty ../examples/overlay.nfj
./nfj --pretty ../examples/baskets.nfj
./nfj --pretty ../examples/pairs.nfj
./nfj -e 'x := 3; y := 4; [x, y] = [y, x]; [x, y]'
./nfj -e 'TWICE := {$f: {$x: <$f> <$f> $x}}; <<<TWICE> TWICE> {x:x+1}> 0'
```

The [local bindings](../README.md#local-bindings) example prints `[4, 3]`. The parser translates each binding into a lambda application before checking levels and the requirement that low variables receive [finitary values](../README.md#the-stratification-rule). A tuple binds all its names at once. The last command prints `4`.

Use `./nfj` to read one complete program from stdin. Use `./nfj --batch` for one single-line program per line. In batch mode the first error stops the process. Put flags before the filename or `-e`. Use `--check-only` to parse and check a program without evaluating it, and `--fmt` to format `.nfj` source with [depth-based indentation and explicit separators](../README.md#line-breaks-and-formatting).

The [tab reader](TABS.md) recognises `.nfjt` or `--tabs`. The command-line
entry point is in [CLI.lean](CLI.lean). [Main.lean](Main.lean) provides
ordinary parsing and rendering for the package and its checkers.

Use the native CLI on trusted inputs. The Python prototype retains the original `--sandbox` options and resource budgets. A termination proof gives no bound on practical runtime, memory consumption or stack usage. An invalid call can still produce an evaluation error.

## What Lean proves

The evaluator in [Engine.lean](Engine.lean) returns a value together with a proof of the named evaluation rules. The compiler erases those proofs. The executable does not need to generate a trace or invoke a proof checker each time it runs.

* **Termination.** `Native.evaluate` uses well-founded recursion with no fuel argument. [Calls.lean](Calls.lean) derives accessibility of recursive calls from strong normalisation, descent to subterms, and a size decrease on transparent global references. The signed-level checker and treatment of top-level definitions are in [Checker.lean](Checker.lean).
* **Soundness.** For any definitions and expression, if `Native.run ds t = .ok v`, then the level check succeeded and the value has a derivation under `Native.Exec`. After erasure, the fully expanded source reaches the result in zero or more reductions of the original model, and the result is strongly normalising. This is `Native.run_sound`. No successful derivation is assumed as input.
* **Parsing.** The [lexer](Lexer.lean) reads one character at a time. The [parser](Parser.lean) uses an explicit stack of pending grammar tasks. [Lean proves](../research/duplication-depth/native-transfer/ParseTime.lean) that its step budget always suffices. The [cost proof](../research/duplication-depth/native-transfer/FRONTEND.md) includes malformed inputs.
* **Global Flatten.** [Flatten.lean](Flatten.lean) recognises a single outer application at a global definition or the final result. A terminal call becomes a fresh binding followed by a lookup. Each ordinary expression still runs through `Native.evaluate`. [FlattenRun.lean](FlattenRun.lean) proves that the additional step returns exactly `arr rows.flatten` on every array of rows (`finish_flat`) and reports a shape error exactly for other values (`finish_error_iff`). The operation has no local dispatch rule.
* **Reusing the result.** [FlattenSafety.lean](FlattenSafety.lean) proves that rearranging row cells preserves semantic reducibility, including for closures. `checked_calls` proves that the next evaluation is well founded after every successful prefix. `checked_result` proves strong normalisation of the erased result. The [level-span proof](../research/level-span/FlattenTransfer.lean) connects these executions to the counted semantics.
* **Text interface.** `Native.evalText_sound` in [Main.lean](Main.lean) proves that successful text evaluation came from a parsed program that passed the finitary, scope, stratification and placement checks, has a derivation in `Native.Flatten.Semantics` and returned a strongly normalising result. The parser's syntax tree determines the meaning of the input. Programs without the special form use the original `Native.run` and retain its reduction theorem by `Native.Flatten.run_plain`.
* **Formatting.** [Format.lean](Format.lean) proves `formatNfj_preserves_parse`. Every successful `--fmt` result parses to the same named program, including unused definitions.
* **Tab layout.** [Layout.lean](Layout.lean) proves uniqueness of the expansion and syntax tree under the layout grammar. [LayoutProof.lean](LayoutProof.lean) proves strong normalisation from scope. The grammar uses the existing precedence parser as the specification for ordinary syntax.
* **Concrete operations.** [Correspondence.lean](Correspondence.lean) defines the named rules, including low-binder restrictions, short-circuiting, key lookup, fallbacks, Map, Filter, Fold and deep merge. [Laws.lean](Laws.lean) proves that the last occurrence of a key wins and that addition, subtraction and multiplication of successfully decoded integer operands produce the corresponding Lean integer strings. [Link.lean](Link.lean) proves the compiler's optimised global linking traversal equal to the direct definition.
* **Field names and text.** `Keys` keeps the first occurrence of each explicit field name. In [Correspondence.lean](Correspondence.lean), `keyNames_sublist`, `keyNames_nodup` and `mem_keyNames` prove order preservation, uniqueness and coverage. `joinStrings_exact` gives the exact UTF-8 payload size of a successful `Join`. The [hierarchy proof](../research/level-span/KeySupport.lean) traces field names through substitution, folding and merging.
* **Wide objects.** The native compiler uses tail-recursive scans for evaluating fields, reading tables, looking up the last matching field and collecting distinct keys. Lean proves equality with the direct definitions in [Engine.lean](Engine.lean), [Objects.lean](Objects.lean) and [Correspondence.lean](Correspondence.lean). The [wide regression tests](wide.py) check enumeration order and the last value of a repeated key across 100,000 distinct names.
* **Callback results and selection.** The parser expands `{e}` into a singleton object and a projection through a private low binder. `bindArgs` checks the complete value at runtime. `Filter` uses the same callback traversal as `Map`, then `selectLoop` keeps exactly the items with true flags. [Select.sublist and Select.complete](Correspondence.lean) prove the order property and completeness of selection. [Promotion.lean](../research/level-span/Promotion.lean) proves the expansion's result and interval laws.
* **Local updates.** [Parser.lean](Parser.lean) records steps in reverse order. `restore` wraps the final expression in sequential bindings. `closeLoop` passes writes to enclosing locals through a single `Fold`. [Blocks.lean](../research/level-span/Blocks.lean) proves the interval laws for these generated terms.
* **Left folds.** `Bridge.fold_step` relates a left fold to its expansion into nested calls. For a lambda callback, [Engine.lean](Engine.lean) uses a tail-recursive loop. `Bridge.Prefix` in [Calls.lean](Calls.lean) records that the accumulator evaluates the prefix already consumed. `fold_focus` justifies each recursive call within that expansion. Other callable values use the expanded expression directly, so very long folds with those callbacks may run out of stack. Use a lambda such as `{[a,x]: a <Merge> x}` for long input arrays.
* **Trust boundary.** The build imports the original [strong normalisation proof](../lean/NewfoundJSON.lean) directly. Its reduction relation abstracts scalar payloads and key names. The named rules use [Scalar.lean](Scalar.lean) as their executable scalar specification. There is no independent proof of IEEE-754 compatibility, full equivalence to CPython, rejection completeness, the text grammar, the static check for finitary arguments or rendering of evaluation results. The native build relies on Lean's compiler and runtime and the host toolchain.

Lean checks `Native.evaluate`, `Native.run_sound`, `Native.Flatten.run_sound` and `Native.evalText_sound` with `--trust=0`. Their reported axiom dependencies are confined to `propext` and `Quot.sound`. See [VERIFY.txt](VERIFY.txt) for the clean build and test log.

## Performance

These measurements predate the change to the explicit parser stack. Median time per complete request on one Linux x86-64 machine with an AMD EPYC 9V74 CPU and Python 3.12.16. Each timed request includes input, parsing, static checks, evaluation, formatting and output. The persistent measurements reuse a process for each language. The one-shot measurements start a new process for each program.

| Program | Persistent Python | Persistent native | Speedup | One-shot speedup |
|---|---:|---:|---:|---:|
| Failover | 0.774 ms | 0.150 ms | 5.2× | 15.1× |
| Overlay | 1.307 ms | 0.244 ms | 5.4× | 14.7× |
| Church 16 | 0.460 ms | 0.075 ms | 6.2× | 15.4× |
| Map 1,000 integers | 19.234 ms | 2.981 ms | 6.5× | 11.6× |
| Divide 1,000 integers by 3 | 13.014 ms | 5.240 ms | 2.5× | 8.0× |
| Map 10,000 integers | 146.400 ms | 30.274 ms | 4.8× | 6.1× |

[benchmark.py](benchmark.py) alternates the two implementations across seven rounds. Every measured output is compared byte for byte. Both configuration examples are flattened to one line for the line-based protocol. [BENCHMARK.txt](BENCHMARK.txt) records the full timings and repetition counts. Results depend on hardware, system load and the input program.

## Reproduce

Use Bash and the Lean 4.19.0 toolchain specified in `lean-toolchain`, with `lean` and `leanc` on the path. Python 3.10 or later is needed for comparisons. No Mathlib or pip dependencies are required.

```sh
./build.sh                # check all Lean modules and compile nfj
python3 check.py          # prototype tests and direct comparisons
python3 wide.py           # large arrays and floating-point cases
python3 benchmark.py      # one-shot and persistent timings
```

`./verify.sh` combines the build and both test commands. The suite compares values, static checks and rejections across both interpreters. The cases include sequential and simultaneous local bindings, shadowing, nested patterns, malformed input and level clashes. Errors are compared by acceptance status, as diagnostics differ. The wider tests compare 26,287 floating-point literals, a map and a filter over 200,000 integers and both a fold and a mutable total over 100,000 integers. These tests are empirical checks of compatibility.

NewfoundJSON is distributed under the [BSD 3-Clause licence](../LICENSE), copyright 2026 R. Gutin.
