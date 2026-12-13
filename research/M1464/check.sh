#!/usr/bin/env bash
set -euo pipefail
lake env lean -DwarningAsError=true research/M1464/OscillationCarriers.lean | tee /tmp/m1464-axioms
python3 - <<'PY'
import re
s=open('/tmp/m1464-axioms').read()
for n in ['closedCarrierRelation','closureOscillation','evaluationGap']:
    m=re.search(r"'OscillationCarriers\."+n+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",s)
    assert m and set((m.group(1) or '').replace(',',' ').split()) <= {'propext','Classical.choice','Quot.sound'},n
PY
