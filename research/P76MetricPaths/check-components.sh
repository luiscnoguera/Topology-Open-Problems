#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = c44e0c8ee63ca166450922a373c7409c5d26b00b
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
compile() {
  lake env lean -DwarningAsError=true -o "$tmp/$1.olean" "$2" 2>&1 | tee "$tmp/$1.log"
}
compile RelationalCertificates solved/derived/RelationalCertificates/RelationalCertificates.lean
compile Components research/P76MetricPaths/Components.lean
compile PerfectRecovery research/P76MetricPaths/PerfectRecovery.lean
compile Core research/P76MetricPaths/Core.lean
compile OpenPaths research/P76MetricPaths/OpenPaths.lean
python3 - "$tmp" <<'PY'
import pathlib,re,sys
root=pathlib.Path(sys.argv[1])
expected={
    "Components": {"P76Components": "transport_compact preimage_family image_family compresses_descend compresses_retract z_consonant_retract finite_support compresses_local compresses_of_finite_pieces upper_eq upper_open upper_mono upper_preimage upper_finite upper_family z_consonant_perfect_descends consonant_clopen_range"},
    "PerfectRecovery":{"P76PerfectRecovery":"compact_preimage shrink_family consonant_perfect_preimage perfect_clopen_detector"},
    "OpenPaths":{"P76OpenPaths":"harmonic_open_chain_cover individual_open_chain_cover","P76EmptyCases":"empty_domain empty_target"}
}
for file,groups in expected.items():
    log=(root/(file+".log")).read_text()
    assert "sorryAx" not in log, file
    for ns,names in groups.items():
        for name in names.split():
            label=ns+"."+name
            m=re.search("'"+re.escape(label)+r"' depends on axioms: \[([^\]]*)\]",log)
            assert m and set(m.group(1).replace(',',' ').split()) <= {"propext","Classical.choice","Quot.sound"},label
PY
