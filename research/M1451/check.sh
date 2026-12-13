#!/usr/bin/env bash
set -euo pipefail
lake env lean -DwarningAsError=true research/M1451/FiniteEnds.lean | tee /tmp/m1451-axioms
python3 - <<'PY'
import re
s=open('/tmp/m1451-axioms').read()
for n in ['onePort','finitePortBound']:
    m=re.search(r"'CantorEnds\."+n+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",s)
    assert m and set((m.group(1) or '').replace(',',' ').split()) <= {'propext','Classical.choice','Quot.sound'},n
PY
