# Incremental duplication depth inference

The compiled checker accepts ordinary NewfoundJSON source. For a file or `-e` expression the maximum duplication depth defaults to 6. Override it with `-d N` or `--depth N`. No source annotations are required. Lean proves that it returns exactly the same proposal, acceptance decision and execution result as the [reference implementation](GENERATION.md).

## Running it

From this directory, with Lean 4.19.0 and Python 3.10 or later, run

```sh
bash verify.sh --keep
.build/nfj-depth ../examples/four.nfj
.build/nfj-depth -d 1 -e '<<Map> {x:x+1}> [1,2,3]'
```

These print `4` and `[2, 3, 4]`. For repeated requests keep a process open. Each stream request still specifies its own limit in a JSON pair containing the depth and a string of source code.

```sh
printf '%s\n' '[0,"let x=1 in [x,x]"]' '[1,"let x=1 in [x,x]"]' | .build/nfj-depth --check-stream
```

The first response is `{"certified":false}` and the second is `{"certified":true}`. Both uses of `x` require a copy. Depth 1 permits them. This mode checks the certificate against the parsed source. Use `--stream` to include the ordinary finitary and stratification checks and execution. A certified program can give a language error such as division by zero.

The Python wrapper selects the compiled executable when available. `python3 checked.py --lean` uses Lean for both stages. Without `--lean` the Python worklist constructs a proposal for the same Lean verifier. The interpreted drivers remain available when only the Lean modules have been built.

## Minimum duplication depth

Use `--infer` to print the least duplication depth the Lean checker accepts for a source file or expression. It skips evaluation.

```sh
.build/nfj-depth --infer ../examples/four.nfj
.build/nfj-depth --infer -e 'DUP = {$x: [$x, $x]}; <DUP> <DUP> <DUP> 0'
.build/nfj-depth --infer -e 'DUP = {$x: [$x, $x]}; [<DUP> 0, <DUP> 0, <DUP> 0]'
```

These print `3`, `3` and `1`. In the second program, a zero in the final result has been copied three times along its path. In the third, the three zeros are independent. Each is copied once.

The checker runs inference once at the chosen cap (default 6), validates the evidence once and scans the copy records. Each record gives the history *before* the copy. The required depth is the maximum history length plus one, or zero when there are no copies. The scan takes time linear in the number of records plus their history lengths.

Why can a smaller limit never hide a necessary copy? The first rule that would create a history longer than the limit also requires a copy record whose input history still fits. That record survives and forces rejection. [DepthBoundary](DepthBoundary.lean) proves this for the propagation rules, including copies of captured values and callbacks. [DepthAgreement](DepthAgreement.lean) shows that whenever either run has no such obstruction, both limits produce identical tables. [DepthValidation](DepthValidation.lean) then shows that changing the depth fields preserves validation of those tables.

[MinimumDepth](MinimumDepth.lean) proves two results for every source string.

- If `Quick.minimum src cap` returns `some k`, then `k ≤ cap` and for **every** natural number `b`, `Quick.generate src b` succeeds exactly when `k ≤ b` (`minimum_exact`).
- It returns `none` exactly when every bound up to and including `cap` fails (`minimum_none`). A refusal can also mean invalid syntax. It gives no answer for larger bounds.

The minimum concerns the Lean source checker. Its static analysis can include paths that evaluation never takes. The theorem makes no minimality claim over arbitrary external certificates. The fixed cap keeps the existing polynomial guarantee applicable to inference and verification. The separate stratification and finitary checks still run when executing a program.

For repeated queries, `--infer-stream` takes the same input pairs as `--check-stream`. Each response is either `{"minimum":k}` with a numeric `k` or `{"rejected":true}`.

## How inference avoids repeated work

A rule can read an empty entry. For example, in `<f> x`, a call can be discovered before the possible results of its body are known. The rule must run again when the first result arrives. Forgetting this dependency would silently lose valid programs.

[Dependencies](Dependencies.lean) records the entries a rule consulted, including empty reads. [TrackedRules](TrackedRules.lean) shows that these reads yield the same rows in the same order as the previous indexed rules. [Worklist](Worklist.lean) proves that a sleeping rule can contribute only rows already installed or rows the depth and size bounds would discard.

The [scheduler](Incremental.lean) uses ordered batches. It runs new tasks and those whose inputs changed. Each batch reads one snapshot, then installs its new facts. This preserves the reference ordering, including the order of the certificate rows. The [implementation](Sweep.lean) scans task metadata to decide which rules to run. A 64-bit mask quickly rules out disjoint sets of reads and writes. When masks overlap it consults the set of changed hashes. Hash collisions can wake an extra task. They cannot suppress a necessary task, change fact equality or add a spurious conclusion.

The [verifier](FastCheck.lean) builds separate indexes from the supplied evidence. It preserves the first matching entry even in a table with duplicate keys. When checking copies, object calls and merges it visits only keys that can contribute premises. It still respects the certificate's key domain and checks captured slots separately. No assumption about which producer wrote the evidence is required.

## Exact statements

| Theorem | Guarantee |
|---|---|
| [FastCheck.check_eq](FastCheck.lean) | For every named tree, depth and evidence value, the Boolean result equals `Depth.check`. |
| [FastCheck.validate_eq](FastCheck.lean) | For every request, the complete gate returns exactly the same parsed program or refusal as `Front.validate`. |
| [Quick.propose_eq](FastPath.lean) | Every source and depth yield the original proposal, including unsuccessful proposals and parse failures. |
| [Quick.generate_eq](FastPath.lean) | The same certificate is returned on success. The set of refusals is identical. |
| [Quick.run_eq and Quick.replay_eq](FastPath.lean) | Source execution and external certificate replay agree with the original functions, including language errors. |

The equalities are Lean source-level theorems. The [existing polynomial bound](SourceTime.lean) uses the reference accounting model. These proofs do not establish a new worst-case degree, a time limit, compiler correctness or a formal equivalence between Python and Lean.

## Compiled measurements

All times are milliseconds. Each sample begins with a source string, constructs a fresh proposal and checks it against a second parse. The timed interval excludes process startup, outer JSON transport, evaluation and rendering. The compiled baseline uses the [previous indexed generator](IndexedGenerate.lean) and original verifier. Both versions are in the same executable.

| Corpus position | Depth | Previous combined | Inference | Verification | New combined | New p95 |
|---|---:|---:|---:|---:|---:|---:|
| 42 | 3 | 3.107 | 0.571 | 0.131 | 0.707 | 0.951 |
| 43 | 3 | 5.403 | 1.176 | 0.192 | 1.384 | 1.886 |
| 44 | 6 | 80.260 | 6.887 | 1.127 | 8.075 | 9.904 |
| 45 | 6 | 98.597 | 3.871 | 0.915 | 4.855 | 5.937 |
| 65 | 2 | 27.728 | 3.404 | 0.948 | 4.448 | 9.963 |
| 66 | 2 | 161.582 | 4.071 | 1.180 | 5.325 | 6.334 |

The table gives medians except in the last column. Combined medians are computed from the total for each request, so they may differ from the sum of the two stage medians. Positions are zero-based in [the corpus](../../../native/programs.json). Each case had two warmups, 11 measured reference runs for the six cases above and 51 measured incremental runs. The other 67 programs used depth 6. The p95 column uses the nearest rank.

On this Linux x86-64 machine, all 73 programs had a median and p95 below 10 ms for the combined interval. Four of 3,723 samples exceeded 10 ms. The maximum was 11.689 ms. A separate launch and exit with an empty stream took 34.728 ms at the median. With the process already running, case 44 took 8.594 ms at the median and 11.742 ms at p95 including the round trip through a pipe.

Run [the benchmark](benchmark.py) after building. The measurements and checks are recorded in [VERIFY.txt](VERIFY.txt).

```sh
python3 benchmark.py --all
```
