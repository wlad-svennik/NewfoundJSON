#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD"
export PYTHONDONTWRITEBYTECODE=1
test -z "$(grep -Enw 'sorry|admit|axiom|native_decide|unsafe' -- *.lean || true)" || {
    echo 'Unexpected proof escape or extra axiom. Inspect the sources.' >&2
    exit 1
}
python3 --version
python3 kernel_examples.py | cmp - Examples.lean
bash build.sh
python3 -m unittest -q
python3 replay_tests.py
python3 certified.py -d 3 examples/four.nfj
python3 certified.py -d 3 examples/grid.nfj
echo 'Verification passed.'
