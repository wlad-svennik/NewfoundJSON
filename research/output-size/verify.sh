#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
bash build.sh
# Compare against the unchanged native CLI, built with its own main function.
bash ../../native/build.sh
# Also check every proof module against the original, untrimmed Main.olean.
mkdir -p .build/audit
for module in Wire Bounds Symbolic Routing Analyse GateSize; do
  LEAN_PATH=.build/audit:../../native/.build lean --trust=0 -DwarningAsError=true \
    -o ".build/audit/$module.olean" "$module.lean"
done
python3 -m unittest -v test_size.py
python3 demo.py --compare-native
python3 demo.py --markdown | diff -u DEMOS.md -
echo "Documentation matches the live reports."
