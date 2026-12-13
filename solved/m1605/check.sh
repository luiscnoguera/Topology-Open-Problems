#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT
for f in solved/m1605/Recovery.lean solved/m1606/Gap.lean solved/m1603/Degree.lean; do lake env lean -DwarningAsError=true "$f" 2>&1 | tee -a "$tmp"; done
python3 - "$tmp" <<'PY'
import pathlib,re,sys
log=pathlib.Path(sys.argv[1]).read_text()
assert "sorryAx" not in log
for name in ["finite_stage","kernel_transfer","stable_gap","stable_hit","impossible_degree"]:
    m=re.search("'Madrid."+name+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",log)
    assert m and set((m.group(1) or "").replace(","," ").split()) <= {"propext","Classical.choice","Quot.sound"},name
print("Madrid kernels passed.")
PY
