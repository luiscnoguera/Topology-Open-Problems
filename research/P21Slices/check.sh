#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
export LEAN_PATH="$d"
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = c44e0c8ee63ca166450922a373c7409c5d26b00b
for f in solved/derived/RelationalCertificates/RelationalCertificates solved/P19/OrderedCuts research/lean-completion/MonotoneBook; do
  lake env lean -DwarningAsError=true -o "$d/${f##*/}.olean" "$f.lean" >"$d/${f##*/}.log"
done
lake env lean -DwarningAsError=true research/P21Slices/Slice.lean | tee "$d/run"
! grep -q sorryAx "$d"/*.log "$d/run" || exit 1
diff -w research/P21Slices/axioms.txt "$d/run"
