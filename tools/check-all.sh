#!/usr/bin/env bash
# Run from any directory. Needs Lean with leanc, Python 3.10+ and Node.js.
set -euo pipefail
cd "$(dirname "$0")/.."

# The transfer checker builds in a temporary directory outside this checkout.
# Make elan select the same toolchain there as in each source directory.
ELAN_TOOLCHAIN=$(<lean/lean-toolchain)
export ELAN_TOOLCHAIN PYTHONDONTWRITEBYTECODE=1
for pin in native/lean-toolchain research/*/lean-toolchain; do
    cmp lean/lean-toolchain "$pin"
done
version=$(lean --version)
echo "$version"
if [[ $version != "Lean (version ${ELAN_TOOLCHAIN##*:v},"* ]]; then
    echo "Expected $ELAN_TOOLCHAIN. Check your PATH or install it with elan." >&2
    exit 1
fi
command -v leanc
python3 --version
node --version

check() {
    printf '\n==> %s\n' "$*"
    "$@"
}

check bash lean/check.sh
check bash research/level-span/verify.sh
check python3 -m unittest discover -s research/level-span -v
check bash research/duplication-depth/verify.sh
# Keep the checked binary so tests/test_depth_api.py runs in this checkout.
check bash research/duplication-depth/native-transfer/verify.sh --keep
test -x research/duplication-depth/native-transfer/.build/nfj-depth
check bash native/verify.sh
check python3 research/level-span/compare.py
check bash research/output-size/verify.sh
check python3 -m unittest discover -s tests -v
