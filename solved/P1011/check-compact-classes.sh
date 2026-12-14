#!/usr/bin/env bash
set -euo pipefail
root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cd "$root"
lake env lean --root="$root/solved/derived/SourceOrbits" -DwarningAsError=true \
  -o "$tmp/SourceOrbits.olean" solved/derived/SourceOrbits/SourceOrbits.lean
lake env bash -c '
  export LEAN_PATH="$1:${LEAN_PATH:-}"
  lean --root="$2/solved/P1011" -DwarningAsError=true "$2/solved/P1011/CompactClasses.lean"
' bash "$tmp" "$root" | tee "$tmp/axioms.txt"
python3 - "$tmp/axioms.txt" <<'PY'
import re, sys
text = open(sys.argv[1], encoding="utf-8").read()
data = dict(re.findall(r"(?m)^'([^']+)' (depends on axioms: \[[^\n]*\]|does not depend on any axioms)$", text))
expected = {"P1011CompactClasses." + suffix for suffix in (
    "P1011d_Eberlein_coordinates", "P1011d_Gulko_coordinates", "P1011d_Rosenthal")}
assert expected <= set(data), expected - set(data)
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, report in data.items():
    if "[" in report:
        axioms = {a.strip() for a in report.split("[", 1)[1][:-1].split(",")}
        assert axioms <= allowed, (name, axioms - allowed)
print("Three P1011(d) conclusions checked; standard axioms only.")
PY
