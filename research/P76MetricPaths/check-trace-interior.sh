#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = c44e0c8ee63ca166450922a373c7409c5d26b00b
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lake env lean -DwarningAsError=true -o "$tmp/RelationalCertificates.olean" solved/derived/RelationalCertificates/RelationalCertificates.lean > "$tmp/dependency.log" 2>&1 || { tail -100 "$tmp/dependency.log"; exit 1; }
lake env lean -DwarningAsError=true -o "$tmp/DirectObservation.olean" research/P76MetricPaths/DirectObservation.lean | tee "$tmp/direct.log"
lake env lean -DwarningAsError=true research/P76MetricPaths/TraceInterior.lean 2>&1 | tee "$tmp/trace.log"
python3 - "$tmp/direct.log" "$tmp/trace.log" <<'PY'
import pathlib,re,sys
groups=[
("P76DirectObservation","localFamily_compact constant_observation constant_clopen_test clopen_tests_iff escape_empty escape_union escape_finset escape_compact_patch constant_escape_consonant direct_escape_detector compact_of_bad bad_of_compact z_consonance_observation_closed consonance_absorbed conditional_generation_iff"),
("P76TraceInterior","hull_closed core_compact core_le core_le_original unionTranslate_compact core_trace trace_exact traceFamily_compact trace_recover meet_top_of_consonant trace_activation trace_detector")]
for path,(ns,names) in zip(sys.argv[1:],groups):
    log=pathlib.Path(path).read_text()
    assert "sorryAx" not in log
    for name in names.split():
        label=ns+"."+name
        m=re.search("'"+re.escape(label)+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",log)
        assert m and set((m.group(1) or "").replace(',',' ').split()) <= {"propext","Classical.choice","Quot.sound"},label
    print(ns, len(names.split()), "reports passed the standard axiom allowlist.")
PY
