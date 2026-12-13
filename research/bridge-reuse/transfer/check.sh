#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
d=research/bridge-reuse/transfer
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
{
  echo 'import Mathlib'
  for file in "$d"/../batch-02/CompactTraces.lean "$d"/../batch-05/CompactCoverQuotient.lean "$d"/Tail.lean "$d"/Recovery.lean; do
    sed '/^import /d' "$file"
    echo
  done
} > "$tmp/Integrated.lean"
lake env lean -DwarningAsError=true "$tmp/Integrated.lean" | tee "$tmp/log"
! grep -q sorryAx "$tmp/log" || exit 1
test "$(grep -c 'depends on axioms' "$tmp/log")" = 10
