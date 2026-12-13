#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = c44e0c8ee63ca166450922a373c7409c5d26b00b
tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT
lake env lean -DwarningAsError=true research/M130/GraphCarriers.lean 2>&1 | tee "$tmp"
python3 - "$tmp" <<'PY'
import pathlib,re,sys
log=pathlib.Path(sys.argv[1]).read_text()
assert "sorryAx" not in log
names="left_gap_countable right_gap_countable gap_cover_countable graph_cover graph_port_control".split()
for name in names:
    m=re.search("'M130."+name+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",log)
    assert m and set((m.group(1) or "").replace(","," ").split()) <= {"propext","Classical.choice","Quot.sound"},name
print("m130:",len(names),"reports passed.")
PY
