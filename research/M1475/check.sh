#!/usr/bin/env bash
set -euo pipefail
lake env lean -DwarningAsError=true research/M1475/ClosedGraphCarriers.lean | tee /tmp/m1475-axioms
python3 - <<'PY'
import re
s=open('/tmp/m1475-axioms').read()
for n in ['vertical_unique','recovered_forward','recovered_backward','recovered_extension']:
    m=re.search(r"'ClosedGraphCarriers\."+n+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",s)
    assert m and set((m.group(1) or '').replace(',',' ').split()) <= {'propext','Classical.choice','Quot.sound'},n
PY
