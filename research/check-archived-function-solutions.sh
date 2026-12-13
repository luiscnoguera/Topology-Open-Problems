#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = c44e0c8ee63ca166450922a373c7409c5d26b00b
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
compile() { lake env lean -DwarningAsError=true -o "$tmp/$1.olean" "$2"; }
{
compile RelationalCertificates solved/derived/RelationalCertificates/RelationalCertificates.lean
compile P56P57Certificates solved/P56/P56P57Certificates.lean
compile ClassRecovery solved/P58-P59/ClassRecovery.lean
compile P53RectangularClosure solved/P53/P53RectangularClosure.lean
compile P81RectangleTransfers solved/P81/P81RectangleTransfers.lean
compile CompactParameterRecovery solved/P72-P73/CompactParameterRecovery.lean
compile P70Book solved/P70/P70Book.lean
compile P80ReturnPatches solved/P80/P80ReturnPatches.lean
compile P79CommonPresentation solved/P79/P79CommonPresentation.lean
} | tee "$tmp/book.log"
python3 - "$tmp/book.log" <<'PY'
import pathlib,re,sys
log=pathlib.Path(sys.argv[1]).read_text()
assert "sorryAx" not in log
for name in ["ClassRecovery.P58_book","ClassRecovery.P59_book","P70Book.P70_sufficient","HarmonicCertificate.P79_common_presentation","P80Return.P80_book"]:
    m=re.search("'" + re.escape(name) + r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",log)
    assert m and set((m.group(1) or "").replace(","," ").split()) <= {"propext","Classical.choice","Quot.sound"},name
print("All five book-level reports passed")
PY
