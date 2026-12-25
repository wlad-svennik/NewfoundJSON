#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"
proof=$PWD
native=$(cd ../../../native && pwd)
depth=$(cd .. && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
case "${1:-}" in
    "") ;;
    --keep|--build-only) ;;
    *) echo "usage: bash verify.sh [--keep|--build-only]" >&2; exit 2 ;;
esac
lean --version
# Fail if the instrumented copy diverges from the current native engine.
python3 instrument.py "$native/Engine.lean" | cmp - Clock.lean
if grep -Enw 'sorry|admit|axiom|native_decide|unsafe' -- *.lean; then
    echo "Unexpected proof escape in transfer files" >&2
    exit 1
fi
# Compile all inputs from source. No previously built repository module is on LEAN_PATH.
cp "$native"/../lean/NewfoundJSON.lean "$native"/*.lean "$tmp/"
core=(Accounting Model Copy Fill Binding Mapping Filtering Folding Merge Dispatch Steps Theorem Integers Wire Meter Queries PatternAudit Audit)
for name in "${core[@]}"; do cp "$depth/$name.lean" "$tmp/"; done
# The native and depth projects both have a module named Named.
cp "$depth/Named.lean" "$tmp/DepthNamed.lean"
sed 's/^import Named$/import DepthNamed/' "$depth/Size.lean" > "$tmp/DepthSize.lean"
sed 's/^import Size$/import DepthSize/' "$depth/Examples.lean" > "$tmp/DepthExamples.lean"
# Keep the ordinary native command in this build under a different name.
# The checked executable has its own entry point.
sed 's/^def main (args/def originalMain (args/' "$native/Main.lean" > "$tmp/Main.lean"
objects=()
workers=()
cd "$tmp"
export LEAN_PATH=$PWD
for mod in NewfoundJSON Named Objects Scalar Correspondence Calls Checker MergeDepth Link Engine Laws Lexer Parser Purity Main \
    "${core[@]}" DepthNamed DepthSize DepthExamples Clock Decimal FloatRange Growth Tokens Shape Mass Clone Args Match Compile Beta Tables Extent Tree Span \
    Cost Loops DataEval MapEval FoldEval LazyPay DispatchPay CallsPay AppPay ArithPay Direct Evaluator Globals Top AdditiveData AdditiveEval AdditiveCalls AdditiveRun Transfer \
    Erase EraseCalls EraseEngine NativeBound Payload SizeLimit Relate Gate Widths BitMeter Escapes Print Request Complete Instances \
    DictWork MergeWork SortWork CompareWork ScopeWork BindWork Operations LinkWork \
    Ripple Divide DecimalLoop DigitsWork Rounding FloatWork ReadWork SignedWork NumericWork \
    ScalarWork TextWork Monotonicity PrimitiveCost OutputWork PolynomialWork PrimitiveTests \
    BufferWork RenderWork PrintedWork DegreeWork RenderTests \
    FrontSize GroupTime CheckTime Preparation ScanTime StackTime ParseTime FrontBill TokenTime \
    FrontCheck Padding Branching MatchTime GateTime WholeCost FrontTests \
    FactSpace Saturate Propagate RuleTime Generate PackSize ConvertSize GenBound SourceTime GenTests \
    FactIndex IndexedRules IndexedGenerate IndexWork IndexedTests BenchInference \
    FastCheck Dependencies TrackedRules Worklist Incremental Sweep FastPath FastTests \
    DepthBoundary DepthAgreement DepthValidation MinimumDepth FastCLI; do
  # Wheel builds still check the proofs and the executable. Leave the
  # example suites and cross-interpreter tests to the full verification run.
  if [[ "${1:-}" == --build-only ]]; then
    case "$mod" in DepthExamples|Instances|*Tests|BenchInference) continue ;; esac
  fi
  echo "Checking $mod"
  if [[ -f "$proof/$mod.lean" ]]; then cp "$proof/$mod.lean" .; fi
  lean --trust=0 -DwarningAsError=true -o "$mod.olean" -c "$mod.c" "$mod.lean"
  leanc -O3 -c "$mod.c" -o "$mod.o" &
  workers+=("$!")
  objects+=("$mod.o")
done
for worker in "${workers[@]}"; do wait "$worker"; done
leanc -O3 -o nfj-depth "${objects[@]}"
if command -v strip >/dev/null; then strip nfj-depth; fi
if [[ "${1:-}" != --build-only ]]; then
    python3 "$proof/check_gate.py" "$tmp"
    echo 'Native transfer verification passed.'
fi
if [[ "${1:-}" == --keep || "${1:-}" == --build-only ]]; then
    mkdir -p "$proof/.build"
    # A running Lean process may have an old module memory-mapped.
    # Replace files by rename so its existing mappings stay intact.
    stage=$(mktemp -d "$proof/.build/.modules.XXXXXXXX")
    trap 'rm -rf "$tmp" "$stage"' EXIT
    if [[ "$1" == --keep ]]; then cp ./*.olean "$stage/"; fi
    cp nfj-depth "$stage/"
    mv -f "$stage"/* "$proof/.build/"
fi
