#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = c44e0c8ee63ca166450922a373c7409c5d26b00b
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
lake env lean -DwarningAsError=true research/P25ElementaryLifts/ElementaryLifts.lean 2>&1 | tee "$tmp/check.log"
python3 - "$tmp/check.log" <<'PY'
import pathlib,re,sys
log=pathlib.Path(sys.argv[1]).read_text()
assert "sorryAx" not in log
names="protected_pair finite_crossings model_fully_closed fully_closed_factor one_visit_control section_from_ports interleaved_lub interleaved_images".split()
for name in names:
    label="P25ElementaryLifts."+name
    m=re.search("'"+re.escape(label)+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",log)
    assert m and set((m.group(1) or "").replace(","," ").split()) <= {"propext","Classical.choice","Quot.sound"},label
print("P25:",len(names),"reports passed the standard axiom allowlist.")
PY
