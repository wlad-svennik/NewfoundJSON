#!/usr/bin/env bash
# Run the installed commands and both API suites away from the source package.
set -euo pipefail
if [[ $# != 1 ]]; then
    echo "usage: bash tests/check_wheel.sh PATH_TO_WHEEL" >&2
    exit 2
fi
repo=$(cd "$(dirname "$0")/.." && pwd)
wheel=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
unset PYTHONPATH LEAN_PATH
python3 -m venv env
env/bin/python -m pip install --no-index --no-deps "$wheel"
env/bin/python -m pip check

# Limit the runtime PATH to this environment. In particular no command
# can find a separate Lean installation or a system-wide NewfoundJSON CLI.
(
    export PATH="$tmp/env/bin"
    python -I "$repo/tests/test_depth_api.py"
    python -I "$repo/research/output-size/test_api.py"
    [[ $(nfj "$repo/examples/fibonacci.nfjt") == 21 ]]
    nfj --to-tabs "$repo/examples/fibonacci.nfj" > generated.nfjt
    [[ $(nfj generated.nfjt) == 21 ]]
    nfj --tabs-html "$repo/examples/fibonacci.nfjt" > fib.html
    [[ $(<fib.html) == *$'<span>\t</span>    [a, b]'* ]]
    nfj --to-nfj "$repo/examples/fibonacci.nfjt" > fib.nfj
    nfj --fmt "$repo/examples/fibonacci.nfj" > fib.fmt.nfj
    [[ $(nfj fib.fmt.nfj) == 21 ]]
    [[ $(nfj-depth --infer fib.nfj) == 2 ]]
    python -I - "$repo/examples/fibonacci.nfjt" <<'PY'
import sys
from pathlib import Path
import newfoundjson as nfj

program = nfj.from_tabs(Path(sys.argv[1]).read_text())
assert nfj.evaluate(nfj.format_nfj(program), max_depth=2) == 21
assert nfj.infer_depth(program) == 2
schema = {"type": "array", "maxItems": 8, "items": {"type": "integer", "x-maxEncodedBytes": 3}}
with nfj.compile(nfj.from_tabs("Map\n\t{x:x+1}\n\t\tINPUT"), schema,
                 max_output_bytes=64, max_work=300) as plan:
    assert plan.run([19, 49]) == [20, 50]
PY
    [[ $(nfj-depth --infer "$repo/examples/fibonacci.nfj") == 2 ]]
    [[ $(nfj-depth -d 2 "$repo/examples/fibonacci.nfj") == 21 ]]
    orders="$repo/research/output-size/examples/01-orders"
    nfj-size "$orders/transform.nfj" "$orders/schema.json" --work --json \
        --input "$orders/input.json" > report.json
    python -I - "$orders/expected.json" <<'PY'
import json
from pathlib import Path
import sys

report = json.loads(Path("report.json").read_text())
expected = json.loads(Path(sys.argv[1]).read_text())
assert report["admitted"] and report["outputs"] == [expected]
PY
)
echo "Installed wheel checks passed."
