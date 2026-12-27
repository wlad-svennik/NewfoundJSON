# Sourced by build.sh and verify.sh after creating .build.
# The duplication-depth project generates DepthSize for its own proofs.
# The decimal lemmas use only Main and check independently without it.
transfer=../duplication-depth/native-transfer
sed '/^import DepthSize$/d' "$transfer/Decimal.lean" > .build/Decimal.lean
proofs=(Decimal FloatRange Growth Wire Bounds Scale FormatSize FloatSize Arithmetic
        Symbolic Lookup MergeCost MergeShape Footprint KeyJoin Primitives FoldShape FoldLogic Routing Analyse GateSize
        Meter MeterTrace CallBudget Combinators ExecutionCost WorkPlan
        Replay ReplayControl NativeWork Fold)

proof_root() {
  case "$1" in
    Decimal) echo .build ;;
    FloatRange|Growth) echo "$transfer" ;;
    *) echo . ;;
  esac
}
