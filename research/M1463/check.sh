#!/usr/bin/env bash
set -euo pipefail
lake env lean -DwarningAsError=true research/M1463/UniformSlices.lean | tee /tmp/m1463-axioms
python3 - <<'PY'
import re
s=open('/tmp/m1463-axioms').read()
for n in ['restrictPullback','exteriorGap','sliceRefinement']:
    m=re.search(r"'UniformSlices\."+n+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",s)
    assert m and set((m.group(1) or '').replace(',',' ').split()) <= {'propext','Classical.choice','Quot.sound'},n
PY
