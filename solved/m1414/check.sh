#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT
lake env lean -DwarningAsError=true solved/m1414/NodecTransfer.lean 2>&1 | tee "$tmp"
python3 - "$tmp" <<'PY'
import pathlib,re,sys
log=pathlib.Path(sys.argv[1]).read_text()
assert "sorryAx" not in log
for name in ["discrete_closed","seq_range_closed","no_external_sequence","frechet_subset_closed","no_frechet_witness"]:
    m=re.search("'M1414."+name+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",log)
    assert m and set((m.group(1) or "").replace(","," ").split()) <= {"propext","Classical.choice","Quot.sound"},name
print("m1414: all five reports passed.")
PY
