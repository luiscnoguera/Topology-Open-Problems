#!/usr/bin/env bash
set -euo pipefail
lake env lean -DwarningAsError=true research/M1474/LocalPowerset.lean | tee /tmp/m1474-axioms
python3 - <<'PY'
import re
s=open('/tmp/m1474-axioms').read()
for n in ['inclusionPreserved','labelReflection','badSetObstruction']:
    m=re.search(r"'LocalPowerset\."+n+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",s)
    assert m and set((m.group(1) or '').replace(',',' ').split()) <= {'propext','Classical.choice','Quot.sound'},n
PY
