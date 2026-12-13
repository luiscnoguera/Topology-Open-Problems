#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
lake env lean -o "$tmp/NodecTransfer.olean" solved/m1414/NodecTransfer.lean
lake env lean -DwarningAsError=true solved/m1411/GroupTransfer.lean 2>&1 | tee "$tmp/replay.log"
python3 - "$tmp/replay.log" <<'PY'
import pathlib,re,sys
log=pathlib.Path(sys.argv[1]).read_text()
assert "sorryAx" not in log
for name in ["discrete_pullback_closed","frechet_discrete","embedded_no_discrete","embedded_no_frechet"]:
    m=re.search("'M1411."+name+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",log)
    assert m and set((m.group(1) or "").replace(","," ").split()) <= {"propext","Classical.choice","Quot.sound"},name
print("m1411: all four reports passed.")
PY
