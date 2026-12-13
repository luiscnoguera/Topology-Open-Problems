#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = c44e0c8ee63ca166450922a373c7409c5d26b00b
export LEAN_PATH="$d"
lake env lean -DwarningAsError=true -o "$d/RelationalCertificates.olean" solved/derived/RelationalCertificates/RelationalCertificates.lean >"$d/import.log"
lake env lean -DwarningAsError=true solved/P28/Quotients.lean | tee "$d/result"
! grep -q sorryAx "$d/import.log" "$d/result" || exit 1
diff -w solved/P28/axioms.txt "$d/result"
