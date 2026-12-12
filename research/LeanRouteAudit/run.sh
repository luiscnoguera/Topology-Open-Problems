#!/usr/bin/env bash
# Run from the detector repository root after installing the pinned Lake cache.
set -euo pipefail
UPSTREAM=10ab89f52a22cc687e7f46bbd39ceadda0a0db40
P83_SOURCE=ea2428daad27199b3cdf7b96b009ecae39261ad2
for ref in "$UPSTREAM" "$P83_SOURCE"; do
  git cat-file -e "$ref^{commit}" || { echo "Missing pinned source; git fetch origin $ref" >&2; exit 1; }
done
root=$(pwd)
out=${1:-$(mktemp -d)}
mkdir -p "$out"
out=$(cd "$out" && pwd)
mkdir -p "$out/src" "$out/build" "$out/logs"
git archive "$UPSTREAM" research solved/P56 solved/derived/RelationalCertificates | tar -xf - -C "$out/src"
git show "$P83_SOURCE:research/P82P83NetworkCompression.lean" >"$out/src/research/P82P83NetworkCompression.lean"

if [[ -z ${ROUTE_LEAN:-} ]]; then
  # Capture absolute dependency paths so Lean can run under --root of the exact snapshot.
  tmp_path=$(lake env printenv LEAN_PATH)
  prefix=$(python3 -c 'import os,sys; print(":".join(os.path.abspath(p) for p in sys.argv[1].split(":") if p))' "$tmp_path")
  tool=$(lake env which lean)
else
  # Optional explicit tool and already warmed absolute Mathlib dependency path.
  tool=$ROUTE_LEAN
  prefix=${ROUTE_LEAN_PATH:?Provide the Mathlib dependency path}
fi
export LEAN_PATH="$out/build:$prefix"
"$tool" --version >"$out/logs/version.txt"
printf 'source=%s\np83_source=%s\n' "$UPSTREAM" "$P83_SOURCE" > "$out/logs/sources.txt"
verify() {
  local name=$1 path=$2 expect=$3 source_root=$4
  local log="$out/logs/$name.log"
  if ! "$tool" -DwarningAsError=true --root="$source_root" -o "$out/build/$name.olean" "$path" > "$log" 2>&1; then
    cat "$log"
    return 1
  fi
  python3 - "$log" "$expect" <<'PY'
import pathlib,re,sys
p=pathlib.Path(sys.argv[1])
s=p.read_text()
rows=re.findall(r"depends on axioms: \[([^\]]*)\]",s)+[""]*s.count("does not depend on any axioms")
expect=sys.argv[2]
assert len(rows)>0 and (expect=='all' or len(rows)==int(expect)), (str(p),len(rows),expect)
assert 'sorryAx' not in s and 'error:' not in s and 'warning:' not in s, str(p)
for a in rows:
    assert set(x.strip() for x in a.split(',') if x.strip()) <= {'propext','Classical.choice','Quot.sound'}, (str(p),a)
print(p.stem,len(rows),'clean')
PY
}
verify P56P57Certificates "$out/src/solved/P56/P56P57Certificates.lean" all "$out/src"
verify P91P92WeakBases "$out/src/research/P91P92WeakBases.lean" 6 "$out/src"
verify P92FiniteLiftCompression "$out/src/research/P92FiniteLiftCompression.lean" 1 "$out/src"
verify P82P83NetworkCompression "$out/src/research/P82P83NetworkCompression.lean" 6 "$out/src"
verify RelationalCertificates "$out/src/solved/derived/RelationalCertificates/RelationalCertificates.lean" all "$out/src"

for pair in ClassRecovery:8 SelectorRecovery:2 NetworkRecovery:2 FiberRecovery:2 SeparatorRecovery:2 \
  CompactWeakBaseRecovery:1 LayerRecovery:1 IsbellRecovery:3 TargetRecovery:4 IsolatedLiftRecovery:2 BoundaryKernel:2; do
  name=${pair%:*}
  verify "$name" "$out/src/research/$name.lean" "${pair#*:}" "$out/src"
done
for pair in RemainderStar:7 SequentialClosedImage:3 CozeroCleaving:2 NetworkScopeControls:3 FiberBoundaryControl:2 RouteTrials:14; do
  name=${pair%:*}
  verify "$name" "$root/research/LeanRouteAudit/$name.lean" "${pair#*:}" "$root"
done
printf 'Logs: %s\n' "$out/logs"
