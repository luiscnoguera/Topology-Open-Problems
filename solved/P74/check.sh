#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = c44e0c8ee63ca166450922a373c7409c5d26b00b
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
compile() {
  lake env lean -DwarningAsError=true -o "$tmp/$1.olean" "$2" > "$tmp/$1.log" 2>&1 || {
    tail -100 "$tmp/$1.log"
    exit 1
  }
}
compile RelationalCertificates solved/derived/RelationalCertificates/RelationalCertificates.lean
compile Witness solved/P74/Witness.lean
compile Transfer solved/P74/Transfer.lean
compile Classification solved/P74/Classification.lean
! grep -q sorryAx "$tmp"/*.log || exit 1
python3 - "$tmp/Classification.log" <<'PY'
import re,sys
log=open(sys.argv[1]).read()
for group,names in {
  'DissonantProjection':'liftFull finiteCompact smallExclusions missingFiber dissonant witness',
  'HarmonicTransfer':'generic_eval_membership generic_harmonic P74_universal_detection',
  'P74':'classification consonanceDetectors anchored singleTest'
}.items():
    for name in names.split():
        label=group+'.'+name
        match=re.search("'"+re.escape(label)+r"' depends on axioms: \[([^\]]*)\]",log)
        assert match and set(match.group(1).replace(',',' ').split()) <= {'propext','Classical.choice','Quot.sound'},label
print(log,end='')
PY
