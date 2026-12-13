#!/usr/bin/env bash
set -euo pipefail
lake env lean -DwarningAsError=true research/M1452/AmbientTransport.lean | tee /tmp/m1452-axioms
python3 - <<'PY'
import re
s=open('/tmp/m1452-axioms').read()
for n in ['rigid_image','transportedSubcarrier','commonDimensionDifferentInvariant','patchDimensionBound','spectrumGlue']:
    m=re.search(r"'CantorTransport\."+n+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",s)
    assert m and set((m.group(1) or '').replace(',',' ').split()) <= {'propext','Classical.choice','Quot.sound'},n
PY
