#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
if grep -Enw 'sorry|admit|axiom|native_decide|unsafe' -- *.lean; then
    echo "Unexpected proof escape in hierarchy files" >&2
    exit 1
fi

transfer=../duplication-depth/native-transfer
# Decimal only needs the evaluator. The transfer also imports the text
# frontend from Main, without bringing in the CLI entry point.
# DepthSize belongs to a separate build. Leave all proof bodies intact.
sed -e 's/^import Main$/import Engine/' -e '/^import DepthSize$/d' \
    "$transfer/Decimal.lean" > "$tmp/Decimal.lean"

modules=(NewfoundJSON Named Objects Scalar Correspondence Calls Checker
         MergeDepth Link Engine Laws Lexer Parser Flatten FlattenSafety FlattenRun Purity Main Decimal FloatRange Growth
         Span Blocks Ranks Polynomial Trace KeyMerge KeySupport Potential Compose
         Overlay Strings Builtin Stable Scope Promotion Fundamental Upper State
         Square Witness Strict Work Hierarchy ConcatBoundary
         SafeFlatten Rows FlattenHierarchy FlattenTransfer Width Shift Cap)
for module in "${modules[@]}"; do
    case "$module" in
        NewfoundJSON) root=../../lean ;;
        Named|Objects|Scalar|Correspondence|Calls|Checker|MergeDepth|Link|Engine|Laws|Lexer|Parser|Flatten|FlattenSafety|FlattenRun|Purity|Main)
            root=../../native ;;
        Decimal) root="$tmp" ;;
        FloatRange|Growth) root="$transfer" ;;
        *) root=. ;;
    esac
    echo "Checking $module"
    lean --trust=0 -DwarningAsError=true --root="$root" \
        -o "$tmp/$module.olean" "$root/$module.lean"
done
