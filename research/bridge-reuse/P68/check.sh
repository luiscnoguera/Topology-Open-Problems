#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
p=research/bridge-reuse/P68
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = c44e0c8ee63ca166450922a373c7409c5d26b00b
lake env lean -DwarningAsError=true -o "$tmp/RelationalCertificates.olean" \
  solved/derived/RelationalCertificates/RelationalCertificates.lean > "$tmp/base.log" || {
    tail -100 "$tmp/base.log"
    exit 1
  }
LEAN_PATH="$tmp" lake env lean -DwarningAsError=true "$p/Detector.lean" | tee "$tmp/proof.log"
! grep -q sorryAx "$tmp/base.log" "$tmp/proof.log" || exit 1
python3 - "$tmp/proof.log" <<'PY'
import re,sys
log=open(sys.argv[1]).read()
names='familyCounterexample retractObstruction noUniversalHarmonicDetector smallHull upper deletion twice diagonal lower counterexample P68_negative'
for name in names.split():
    match=re.search(r"'P68\."+name+r"' depends on axioms: \[([^\]]*)\]",log)
    assert match and set(match.group(1).replace(',',' ').split()) <= {'propext','Classical.choice','Quot.sound'},name
PY
