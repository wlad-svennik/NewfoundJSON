# Indexed inference and the Python worklist

For the current compiled algorithm, proofs and benchmarks, see [incremental inference](INCREMENTAL.md). This page describes the earlier indexed baseline.

Programs need no annotations. As before, `-d` selects the maximum depth the checker may certify. The worklist computes the depth reached while following possible copies. The evidence stays inside the tool. The independent Lean checker and the rules for `TWICE`, `Map`, objects, fallbacks and `Merge` are unchanged.

## What changed

Consider two independent lookups.

```text
[<{"a":1}> "a", <{"b":2}> "b"]
```

The old Python analysis watched both keys on both objects. The new [worklist](../depth.py) subscribes once per object lookup. It sees each existing field and each later addition, including fields introduced by a merge. A fallback still triggers a call with the original argument. The checker still considers every possible field of the object, even when the argument is a literal.

With $n$ disjoint one-field objects, the old lookup rule installed $n(n+1)$ field subscriptions, counting the fallback. This rule now installs $n$ subscriptions and receives $n$ field values. This count applies to the example family. In general there can be many values at a field and many calls to the same object.

The Python worklist also caches the hash of each immutable tag. For a rule combining two sets of values, it keeps the values already delivered on each side. It emits each pair when the second notification runs. This also works when both inputs name the same set. New notifications wait in the queue until the current callback finishes.

The [Lean generator](IndexedGenerate.lean) applies its rules in rounds. Previously it scanned the entire fact list for each read, even to find an empty answer. [FactIndex](FactIndex.lean) maintains a set of known facts and tables of results, object children, array positions, captures and active rules. [IndexedRules](IndexedRules.lean) reads these tables in the original order. All rules in one round still see the same snapshot. New facts are added after that round.

## What Lean proves

For every source string `s` and depth `d`, [IndexedGenerate](IndexedGenerate.lean) proves the following equalities in the namespace `Carry.Gen`.

```lean
Indexed.propose s d  = propose s d
Indexed.generate s d = generate s d
Indexed.run s d      = run s d
```

These cover malformed input, unsuccessful proposals, certificates including row order, and execution including language errors. The proof first identifies each indexed read with a filtered list. It then proves equality of rule outputs, insertion, the successive tables and the final request. It uses no acceptance hypothesis. Both generators retain the same logical counter so that existing proofs and comparisons can use it.

For a snapshot of $n$ facts, consider $q$ distinct requests for result lists. Each old read inspected $n$ facts. The indexed version makes $q$ dictionary queries and returns at most $n$ entries in total. Each fact belongs to just one result list. [IndexWork](IndexWork.lean) proves this bound in `port_work` and the corresponding bound for groups in `group_work`. For repeated requests, `visits_bound` bounds total row visits by $cn$ when no key is requested more than $c$ times.

This is a local work bound. Hash collisions can affect the cost of a dictionary operation. Repeated rounds and large sets of possible calls still cost work. The [polynomial in source size](GENERATION.md) is the existing bound for the list algorithm and its accounting model. The equality proof transfers the results. It does not establish a tighter polynomial for the full indexed implementation or a machine-level bound for hash tables.

## Measurements

The two depth-six manager programs both apply `TWICE` to itself. The numbers below use zero-based positions in [programs.json](../../../native/programs.json). Inference starts with parsed syntax and ends when the Lean request is built. Validation includes the independent parse and evidence checks. Neither timing includes program evaluation.

| Case | Depth | List inference | Indexed inference | Speedup | Validation after indexing |
|---|---:|---:|---:|---:|---:|
| 42 | 3 | 721 ms | 111 ms | 6.5× | 15 ms |
| 43 | 3 | 1,954 ms | 218 ms | 9.0× | 25 ms |
| 44 | 6 | 127,731 ms | 3,259 ms | 39.2× | 442 ms |
| 45 | 6 | 108,011 ms | 2,627 ms | 41.1× | 1,413 ms |
| 65 | 2 | 11,084 ms | 383 ms | 28.9× | 768 ms |
| 66 | 2 | 10,545 ms | 363 ms | 29.0× | 7,789 ms |

These are single elapsed-time measurements in the Lean 4.19.0 interpreter on the same machine. In case 66, validation now dominates. The printed `ticks` column counts the reference rule work, including the skipped rows. It intentionally stays identical.

Python timings below are median process CPU times over 11 interleaved runs of each version on Python 3.12.16. They cover worklist construction and propagation on an already parsed program. They exclude evidence encoding and Lean validation.

| Case | Previous Python | Updated Python | Speedup |
|---|---:|---:|---:|
| 44 | 3.99 ms | 2.37 ms | 1.68× |
| 45 | 5.98 ms | 3.07 ms | 1.95× |
| 65 | 4.78 ms | 1.75 ms | 2.74× |
| 66 | 13.19 ms | 3.30 ms | 4.00× |
| 256 independent one-field lookups | 641.56 ms | 9.03 ms | 71.01× |

The Python comparison covered 138 sources at each depth from 0 through 6, including the repository corpus, nested merges, fallbacks, repeated globals and maps. All 875 successful comparisons agreed on depth, named tree and evidence, allowing a different discovery order for distinct result and child rows. The other 91 comparisons rejected in both versions. Python agreement is tested. The universal equivalence proof concerns the two Lean algorithms.

## Reproduce

Run these commands from this directory. The last command takes the path of the corresponding folder in a trusted copy of the previous release.

```sh
bash verify.sh --keep
export LEAN_PATH="$PWD/.build"
NFJ_BENCH_ROOT="$PWD/../../.." lean --trust=0 -DwarningAsError=true BenchInference.lean
NFJ_REFERENCE=1 NFJ_BENCH_ROOT="$PWD/../../.." lean --trust=0 -DwarningAsError=true BenchInference.lean
python3 ../compare_inference.py /path/to/previous/NewfoundJSON/research/duplication-depth
```

[IndexedTests](IndexedTests.lean) exercises order, repeated rows, projections, depth boundaries and exact agreement of fixed points. [The Python tests](../test_inference.py) exercise late fields, reentrant notifications and sparse lookups. [Verification output](VERIFY.txt) includes the compiled comparisons.
