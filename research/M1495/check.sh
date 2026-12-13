#!/usr/bin/env bash
set -euo pipefail
lake env lean -DwarningAsError=true research/M1495/FiniteRemainderAction.lean | tee /tmp/m1495-axioms
python3 - <<'PY'
import re
s=open('/tmp/m1495-axioms').read()
for n in ['defectCompose','finiteDefectCompose','goodFiberOutsideExceptions']:
    m=re.search(r"'FiniteRemainderAction\."+n+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",s)
    assert m and set((m.group(1) or '').replace(',',' ').split()) <= {'propext','Classical.choice','Quot.sound'},n
PY
