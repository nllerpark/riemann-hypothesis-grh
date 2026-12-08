#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT
root=$PWD
out="$root/.verification"
mkdir -p "$out"
trap 'printf "verify.sh exit=%s\n" "$?" > "$out/verification-status.txt"' EXIT
python3 verification/audit.py integrity
lean --version | tee "$out/toolchain.log"
prefix=$(lean --print-prefix)
for program in lean leanchecker leanexport con-ron leanc; do test -x "$prefix/bin/$program"; done
if [[ ! -e .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
  lake exe cache get > "$out/mathlib-cache.log" 2>&1 || { tail -30 "$out/mathlib-cache.log"; exit 1; }
fi
python3 verification/audit.py environment
start=$SECONDS
lake build GRH > "$out/build.log" 2>&1 || { tail -60 "$out/build.log"; exit 1; }
printf '%s\n' "$((SECONDS-start))" > "$out/build-seconds.txt"
lake env lean verification/Statements.lean > "$out/theorems.log"
"$prefix/bin/lean" -c "$out/closure.c" verification/Closure.lean
"$prefix/bin/leanc" -O2 -o "$out/closure" "$out/closure.c"
lake env "$out/closure" "$prefix" "$out" GRH | tee "$out/closure.log"
python3 verification/audit.py graph
start=$SECONDS
lake env leanchecker --verbose OrbitalMasses.GeneralizedRiemannHypothesis OrbitalMasses.RiemannHypothesis GRH > "$out/leanchecker.log" 2>&1 || { tail -30 "$out/leanchecker.log"; exit 1; }
printf '%s\n' "$((SECONDS-start))" > "$out/leanchecker-seconds.txt"
lake env python3 verification/replay.py
python3 verification/audit.py integrity
echo "Build, theorem types, axiom closure, leanchecker, con-ron and distribution integrity verified."
