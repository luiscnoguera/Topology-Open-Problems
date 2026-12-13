#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = c44e0c8ee63ca166450922a373c7409c5d26b00b
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
compile() { lake env lean -DwarningAsError=true -o "$tmp/$1.olean" "$2"; }
compile RelationalCertificates solved/derived/RelationalCertificates/RelationalCertificates.lean
compile P56P57Certificates solved/P56/P56P57Certificates.lean
compile P53RectangularClosure solved/P53/P53RectangularClosure.lean
compile P81RectangleTransfers solved/P81/P81RectangleTransfers.lean
compile P80CoverSelection solved/P81/P80CoverSelection.lean
compile P81CoverColor solved/P81/P81CoverColor.lean | tee "$tmp/kernel.txt"
lake env lean -DwarningAsError=true solved/P81/P81CoverBook.lean | tee "$tmp/book.txt"
python3 - "$tmp/kernel.txt" "$tmp/book.txt" <<'PY'
import pathlib, re, sys
groups = [
    ("P81CoverColor", "packet_iff_color presentation_transport"),
    ("P81CoverBook", "compactFamily_coverClosed coverClosed_compactFamily colored_iff_scottSeparates qcoverColor_iff_qrect P81_cover_book"),
]
for path, (scope, names) in zip(sys.argv[1:], groups, strict=True):
    log = pathlib.Path(path).read_text()
    assert "sorryAx" not in log
    for name in names.split():
        tag = scope + "." + name
        m = re.search("'" + re.escape(tag) + r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log)
        assert m and set((m.group(1) or "").replace(",", " ").split()) <= {"propext", "Classical.choice", "Quot.sound"}, tag
print("P81: 7/7 cover-color audit reports passed")
PY
