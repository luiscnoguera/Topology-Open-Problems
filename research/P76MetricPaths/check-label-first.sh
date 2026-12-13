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
compile LocalRecovery research/P76MetricPaths/LocalRecovery.lean
compile LabelFirst research/P76MetricPaths/LabelFirst.lean
python3 - "$tmp/LabelFirst.log" <<'PY'
import pathlib,re,sys
log=pathlib.Path(sys.argv[1]).read_text()
assert "sorryAx" not in log
names="recovery_from_two_tests uniform_thinning compact_trace_neighbour compact_trace_union finite_trace_cover running_mono running_contains running_trace closed_trace_recovers label_first_pair consonant_label_first label_first_detector".split()
for name in names:
    label="P76LabelFirst."+name
    m=re.search("'"+re.escape(label)+r"' depends on axioms: \[([^\]]*)\]",log)
    assert m and set(m.group(1).replace(',',' ').split()) <= {"propext","Classical.choice","Quot.sound"},label
PY
