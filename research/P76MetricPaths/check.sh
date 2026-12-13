#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = c44e0c8ee63ca166450922a373c7409c5d26b00b
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lake env lean -DwarningAsError=true -o "$tmp/RelationalCertificates.olean" solved/derived/RelationalCertificates/RelationalCertificates.lean
lake env lean -DwarningAsError=true research/P76MetricPaths/Core.lean | tee "$tmp/core.log"
python3 - "$tmp/core.log" <<'PY'
import re,sys
log=open(sys.argv[1]).read()
names="individual_chain endpoint_membership chain_membership chain_harmonic detecting_sufficient consonant_domain_retract spine_chain positive_open spine_dissonant universal_metric".split()
for name in names:
    label="MetricPathDetectors."+name
    m=re.search("'"+re.escape(label)+r"' depends on axioms: \[([^\]]*)\]",log)
    assert m and set(m.group(1).replace(',',' ').split()) <= {'propext','Classical.choice','Quot.sound'},label
assert 'sorryAx' not in log
PY
