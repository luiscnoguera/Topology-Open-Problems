#!/usr/bin/env bash
set -euo pipefail
lake env lean -DwarningAsError=true research/M116/TailBudget.lean | tee /tmp/m116-axioms
python3 - <<'PY'
import re
s=open('/tmp/m116-axioms').read()
for n in ['delayedIncrement','splitTailBudget','firstCrossing','recoverDominant','anchoredTerm','anchoredSeries']:
    m=re.search(r"'TailBudget\."+n+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",s)
    assert m and set((m.group(1) or '').replace(',',' ').split()) <= {'propext','Classical.choice','Quot.sound'},n
PY
