#!/usr/bin/env bash
set -euo pipefail
lake env lean -DwarningAsError=true research/M1477/CountableBottleneck.lean | tee /tmp/m1477-axioms
python3 - <<'PY'
import re
s=open('/tmp/m1477-axioms').read()
for n in ['finiteOmission','finiteOpenTrace','newIncomparable','incompatibleForcedBits']:
    m=re.search(r"'CountableBottleneck\."+n+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",s)
    assert m and set((m.group(1) or '').replace(',',' ').split()) <= {'propext','Classical.choice','Quot.sound'},n
PY
