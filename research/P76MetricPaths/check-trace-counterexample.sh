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
lake env lean -DwarningAsError=true research/P76MetricPaths/TraceCounterexample.lean 2>&1 | tee "$tmp/counter.log"
python3 - "$tmp/counter.log" <<'PY'
import pathlib,re,sys
log=pathlib.Path(sys.argv[1]).read_text()
assert "sorryAx" not in log
names="section_clopen_tests finite_consonant prime_compact_finite prime_consonant block_not_countable layer_clopen layer_mask_tests hull_finite layer_traces good_compact upper_good no_generator all_cores_fail layer_not_consonant layer_two_consonant counterexample".split()
for name in names:
    label="P76TraceCounterexample."+name
    m=re.search("'"+re.escape(label)+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",log)
    assert m and set((m.group(1) or "").replace(","," ").split()) <= {"propext","Classical.choice","Quot.sound"},label
print("Counterexample:",len(names),"reports passed the standard axiom allowlist.")
PY
