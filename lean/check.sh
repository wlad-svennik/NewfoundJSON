#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean --version
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
lean --trust=0 -DwarningAsError=true -o "$out/NewfoundJSON.olean" NewfoundJSON.lean
LEAN_PATH="$out" lean --trust=0 -DwarningAsError=true Certificates.lean
