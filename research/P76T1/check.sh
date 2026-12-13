#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if [[ -z ${MATHLIB_PACKAGES:-} ]]; then
  MATHLIB_PACKAGES=$PWD/.lake/packages
fi
test "$(git -C "$MATHLIB_PACKAGES/mathlib" rev-parse HEAD)" = c44e0c8ee63ca166450922a373c7409c5d26b00b
export LEAN_PATH="$tmp:$(find "$MATHLIB_PACKAGES" -path '*/.lake/build/lib/lean' | paste -sd:)"
lean --version | grep 6caaee842e94
for i in derived/RelationalCertificates/RelationalCertificates P74/Witness P68/Detector P56/P56P57Certificates P53/P53RectangularClosure P77-P78/Domain; do
  lean -DwarningAsError=true -o "$tmp/${i##*/}.olean" "solved/$i.lean" >"$tmp/${i##*/}.log" || { tail -50 "$tmp/${i##*/}.log"; exit 1; }
done
lean -DwarningAsError=true research/P76T1/Core.lean | tee "$tmp/core.log"
if grep -q sorryAx "$tmp"/*.log; then exit 1; fi
for name in outside finiteBelow bad invisible examples classification; do
  grep -Fxq "'T1Test.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/core.log"
done
