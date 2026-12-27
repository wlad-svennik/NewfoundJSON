#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .build
export LEAN_PATH=.build
modules=(NewfoundJSON Named Objects Scalar Correspondence Calls Checker MergeDepth Link Engine Laws Lexer Parser Flatten FlattenSafety FlattenRun Purity Main TabGrammar TabRows Layout LayoutProof Paste Format CLI)
pids=()
objects=()
for m in "${modules[@]}"; do
  echo "Checking $m"
  root=.
  # Compile the canonical model used by the standalone normalisation proof.
  if [[ "$m" == NewfoundJSON ]]; then root=../lean; fi
  lean --trust=0 -DwarningAsError=true --root="$root" \
    -o ".build/$m.olean" -c ".build/$m.c" "$root/$m.lean"
  leanc -O3 -c ".build/$m.c" -o ".build/$m.o" &
  pids+=("$!")
  objects+=(".build/$m.o")
done
lean --trust=0 -DwarningAsError=true LayoutExport.lean
lean --trust=0 -DwarningAsError=true -o .build/TabCore.olean TabCore.lean
lean --trust=0 -DwarningAsError=true TabComplete.lean
for p in "${pids[@]}"; do wait "$p"; done
leanc -O3 -o nfj "${objects[@]}"
if command -v strip >/dev/null; then strip nfj; fi
