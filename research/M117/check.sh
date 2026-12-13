#!/usr/bin/env bash
set -euo pipefail
lake env lean -DwarningAsError=true research/M117/WeightedCylinder.lean | tee /tmp/m117-axioms
python3 - <<'PY'
import re
s=open('/tmp/m117-axioms').read()
for n in ['badIndexExcluded','convexError']:
    m=re.search(r"'DominatedCylinder\."+n+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",s)
    assert m and set((m.group(1) or '').replace(',',' ').split()) <= {'propext','Classical.choice','Quot.sound'},n
PY
