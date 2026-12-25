#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
bash build.sh
# Compare against the unchanged native CLI, built with its own main function.
bash ../../native/build.sh
# Also check every proof module against the original, untrimmed Main.olean.
mkdir -p .build/audit
source proof-modules.sh
for module in "${proofs[@]}"; do
  dir=$(proof_root "$module")
  LEAN_PATH=.build/audit:../../native/.build lean --trust=0 -DwarningAsError=true \
    --root="$dir" -o ".build/audit/$module.olean" "$dir/$module.lean"
done
PYTHONPATH=../.. python3 -m unittest -v test_size.py test_extensions.py test_work.py test_api.py
python3 demo.py --compare-native
python3 demo.py --markdown | diff -u DEMOS.md -
python3 work_demo.py --compare-native
python3 work_demo.py --markdown | diff -u WORK.md -
echo "Documentation matches the live reports."
