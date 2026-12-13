#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT
for f in solved/m1142/Traces.lean; do lake env lean -DwarningAsError=true "$f" 2>&1 | tee -a "$tmp"; done
python3 - "$tmp" <<'PY'
import pathlib,re,sys
log=pathlib.Path(sys.argv[1]).read_text()
assert "sorryAx" not in log
for name in ["closed_pair_transfer","dense_pair_transfer","diagonal_lift","split_trace","threshold_bound"]:
    m=re.search("'TraceTest."+name+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",log)
    assert m and set((m.group(1) or "").replace(","," ").split()) <= {"propext","Classical.choice","Quot.sound"},name
print("TraceTest kernels passed.")
PY
