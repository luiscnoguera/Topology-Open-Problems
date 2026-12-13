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
compile Detector solved/P68/Detector.lean
compile P56P57Certificates solved/P56/P56P57Certificates.lean
compile P53RectangularClosure solved/P53/P53RectangularClosure.lean
compile Domain solved/P77-P78/Domain.lean
! grep -q sorryAx "$tmp"/*.log || exit 1
python3 - "$tmp/Domain.log" <<'PY'
import re,sys
log=open(sys.argv[1]).read()
names=re.findall(r"^#print axioms (\w+)$",open("solved/P77-P78/Domain.lean").read(),re.M)
assert len(set(names))==34 and {"P77_book","P78_book","concordanceLocal","harmonicLocal"} <= set(names)
for name in names:
    if "'DomainTest."+name+"' does not depend on any axioms" in log:
        continue
    match=re.search(r"'DomainTest\."+name+r"' depends on axioms: \[([^\]]*)\]",log)
    assert match and set(match.group(1).replace(',',' ').split()) <= {'propext','Classical.choice','Quot.sound'},name
print(log,end='')
PY
