#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD"
lean --version
for mod in Accounting Model Copy Fill Binding Mapping Filtering Folding Merge Dispatch Steps Theorem Integers Wire Meter Queries PatternAudit Audit Named Size Recurrences Certified Replay Main Examples Witness; do
    echo "Checking $mod"
    lean --trust=0 -DwarningAsError=true -o "$mod.olean" "$mod.lean"
done
