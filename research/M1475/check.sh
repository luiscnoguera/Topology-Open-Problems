#!/usr/bin/env bash
set -euo pipefail
lake env lean -DwarningAsError=true research/M1475/ClosedGraphCore.lean | tee /tmp/m1475-axioms
python3 - <<'PY'
import re
s=open('/tmp/m1475-axioms').read()
for n in ['openRectangleAvoidsClosure','coreContains','coreFunctional','coreInjective']:
    m=re.search(r"'ClosedGraphCore\."+n+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",s)
    assert m and set((m.group(1) or '').replace(',',' ').split()) <= {'propext','Classical.choice','Quot.sound'},n
PY
