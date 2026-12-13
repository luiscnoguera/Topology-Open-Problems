#!/usr/bin/env bash
set -euo pipefail
lake env lean -DwarningAsError=true research/M1461/LocalTrace.lean | tee /tmp/trace-axioms
python3 - <<'PY'
import re
s=open('/tmp/trace-axioms').read()
for n in ['jointWitness','uniformTransfer','uniqueLimit']:
    m=re.search(r"'LocalTrace\."+n+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",s)
    assert m and set((m.group(1) or '').replace(',',' ').split()) <= {'propext','Classical.choice','Quot.sound'},n
PY
