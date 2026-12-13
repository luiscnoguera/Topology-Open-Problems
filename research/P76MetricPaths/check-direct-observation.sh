#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = c44e0c8ee63ca166450922a373c7409c5d26b00b
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lake env lean -DwarningAsError=true -o "$tmp/RelationalCertificates.olean" solved/derived/RelationalCertificates/RelationalCertificates.lean
lake env lean -DwarningAsError=true research/P76MetricPaths/DirectObservation.lean 2>&1 | tee "$tmp/direct.log"
python3 - "$tmp/direct.log" <<'PY'
import pathlib,re,sys
log=pathlib.Path(sys.argv[1]).read_text()
assert "sorryAx" not in log
names="localFamily_compact constant_observation constant_clopen_test clopen_tests_iff escape_empty escape_union escape_finset escape_compact_patch constant_escape_consonant direct_escape_detector compact_of_bad bad_of_compact z_consonance_observation_closed consonance_absorbed conditional_generation_iff".split()
for name in names:
    label="P76DirectObservation."+name
    m=re.search("'"+re.escape(label)+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",log)
    assert m and set((m.group(1) or "").replace(',',' ').split()) <= {"propext","Classical.choice","Quot.sound"},label
print(f"All {len(names)} requested reports passed the standard axiom allowlist.")
PY
