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
lake env lean -DwarningAsError=true research/P76MetricPaths/RegionalEscape.lean 2>&1 | tee "$tmp/regional.log"
python3 - "$tmp/regional.log" <<'PY'
import pathlib,re,sys
log=pathlib.Path(sys.argv[1]).read_text()
assert "sorryAx" not in log
names="regional_escape_from_projection escape_from_two_parts escape_to_two_parts trace_shrink_regular running_mono running_contains running_open regional_thinning regionalCore_le regionalCore_compact regional_activation shrink_test cofinal_activation regional_detector".split()
for name in names:
    label="P76RegionalEscape."+name
    m=re.search("'"+re.escape(label)+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",log)
    assert m and set((m.group(1) or "").replace(","," ").split()) <= {"propext","Classical.choice","Quot.sound"},label
print("Regional escape:",len(names),"reports passed the standard axiom allowlist.")
PY
