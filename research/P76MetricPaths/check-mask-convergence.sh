#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = c44e0c8ee63ca166450922a373c7409c5d26b00b
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
compile() {
  lake env lean -DwarningAsError=true -o "$tmp/$1.olean" "$2" > "$tmp/$1.log" 2>&1 || { cat "$tmp/$1.log"; exit 1; }
}
compile RelationalCertificates solved/derived/RelationalCertificates/RelationalCertificates.lean
compile DirectObservation research/P76MetricPaths/DirectObservation.lean
compile TraceInterior research/P76MetricPaths/TraceInterior.lean
compile RegionalEscape research/P76MetricPaths/RegionalEscape.lean
lake env lean -DwarningAsError=true research/P76MetricPaths/MaskConvergence.lean 2>&1 | tee "$tmp/mask.log"
python3 - "$tmp/mask.log" <<'PY'
import pathlib,re,sys
log=pathlib.Path(sys.argv[1]).read_text()
assert "sorryAx" not in log
names="mem_finiteMask finiteMask_clopen tail_clopen tail_mono tail_union sequential_masking recuts_converge regional_convergent_masks sequential_activation core_regional_thinning sequential_consonant".split()
for name in names:
    label="P76MaskConvergence."+name
    m=re.search("'"+re.escape(label)+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",log)
    assert m and set((m.group(1) or "").replace(","," ").split()) <= {"propext","Classical.choice","Quot.sound"},label
print("Mask convergence:",len(names),"reports passed the standard axiom allowlist.")
PY
