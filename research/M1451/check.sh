#!/usr/bin/env bash
set -euo pipefail
lake env lean -DwarningAsError=true research/M1451/EndVolume.lean | tee /tmp/end-axioms
python3 - <<'PY'
import re
s=open('/tmp/end-axioms').read()
for n in ['persistentValue','initialComponentInjective','infiniteEndObstruction']:
    m=re.search(r"'EndVolume\."+n+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",s)
    assert m and set((m.group(1) or '').replace(',',' ').split()) <= {'propext','Classical.choice','Quot.sound'},n
PY
