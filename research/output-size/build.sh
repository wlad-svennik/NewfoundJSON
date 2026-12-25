#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .build
export LEAN_PATH=.build
# Link the upstream interpreter as a library. Drop only its CLI entry point.
sed '/^end Native$/q' ../../native/Main.lean > .build/Main.lean
grep -q '^end Native$' .build/Main.lean
source proof-modules.sh
modules=(NewfoundJSON Named Objects Scalar Correspondence Calls Checker MergeDepth Link Engine Laws Lexer Parser Purity Main "${proofs[@]}" Driver)
objs=()
jobs=()
for module in "${modules[@]}"; do
  case "$module" in
    NewfoundJSON) dir=../../lean ;;
    Main) dir=.build ;;
    Named|Objects|Scalar|Correspondence|Calls|Checker|MergeDepth|Link|Engine|Laws|Lexer|Parser|Purity) dir=../../native ;;
    *) dir=$(proof_root "$module") ;;
  esac
  echo "Checking $module"
  lean --trust=0 -DwarningAsError=true --root="$dir" -o ".build/$module.olean" \
    -c ".build/$module.c" "$dir/$module.lean"
  leanc -O2 -c ".build/$module.c" -o ".build/$module.o" &
  jobs+=("$!")
  objs+=(".build/$module.o")
done
for pid in "${jobs[@]}"; do wait "$pid"; done
leanc -O2 -o .build/core "${objs[@]}"
if command -v strip >/dev/null; then strip .build/core; fi
mv .build/core nfj-size-core
