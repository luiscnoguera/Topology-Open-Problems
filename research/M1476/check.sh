#!/usr/bin/env bash
set -euo pipefail
lake env lean -DwarningAsError=true research/M1476/NullRepresentatives.lean | tee /tmp/m1476-axioms
python3 - <<'PY'
import re
s=open('/tmp/m1476-axioms').read()
for n in ['mutualTransport','faithfulRepresentation','separatingCode']:
    m=re.search(r"'NullRepresentatives\."+n+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",s)
    assert m and set((m.group(1) or '').replace(',',' ').split()) <= {'propext','Classical.choice','Quot.sound'},n
PY
