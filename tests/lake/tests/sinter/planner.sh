#!/usr/bin/env bash
# Check the opt-in source planner, cached-route identity, and the direct default.
set -euo pipefail
lake=${LAKE:-lake}
root=$("$lake" env lean --print-prefix)
[[ -x $root/providers/bin/sinter-optimize ]] || exit 0
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
cd "$dir"
unset LEAN_SINTER_WORKER LAKE_SINTER_BACKEND
export LAKE_SINTER_PLANNER=1
cat > lakefile.toml <<'TOML'
name = "demo"
[[lean_lib]]
name = "Producer"
[[lean_exe]]
name = "demo"
root = "Main"
TOML
cat > Producer.lean <<'LEAN'
def price (x : Nat) :=
  (([3,2,7,1] : List Nat).zipIdx (x % 4)).foldl (fun a p => a + p.2 * p.1) 0
def walk : Nat → Nat → Nat
  | 0,s => s
  | i+1,s => walk i ((s + price (s+i) + 13) % 1000003)
LEAN
cat > Main.lean <<'LEAN'
import Producer
def main (args : List String) : IO Unit :=
  IO.println (walk (args.headD "0").toNat! 17)
LEAN
exe=.lake/build/bin/demo
"$lake" -v build demo >auto.log 2>&1 || { tail -40 auto.log; exit 1; }
grep -F 'sinter-optimize selected sinterOptimized' auto.log || { tail -30 auto.log; exit 1; }
test "$("$exe" 3)" = 178
"$lake" build demo --no-build
objcopy -j .text -O binary "$exe" automatic
env -u LAKE_SINTER_PLANNER "$lake" -v build demo >direct.log 2>&1
test "$("$exe" 3)" = 178
grep -q 'compile-olean' direct.log
if grep -q 'sinter-optimize' direct.log; then echo "default build ran the planner"; exit 1; fi
objcopy -j .text -O binary "$exe" original
if cmp -s original automatic; then echo "no machine-code change"; exit 1; fi
"$lake" -v build demo >recheck.log 2>&1
grep -F 'sinter-optimize selected sinterOptimized' recheck.log
objcopy -j .text -O binary "$exe" again
cmp again automatic
# A search-path hit outside the executable trace cannot supply a proof.
echo .lake/build/lib/lean/Main.olean > incomplete
if LEAN_PATH="$PWD/.lake/build/lib/lean" LEAN_SYSROOT="$root" \
    "$root/providers/bin/sinter-optimize" --lake-inputs incomplete Main --entry main \
    --sinterc "$root/providers/bin/sinterc" --require-change -o untracked >missing.log 2>&1; then
  exit 1
fi
grep -F 'untracked planner input' missing.log
test ! -e untracked
# An ordinary build must not execute initializers from the root module.
echo 'initialize IO.FS.writeFile "unexpected-init" "ran"' >> Main.lean
"$lake" -v build demo >init.log 2>&1
test ! -e unexpected-init
grep -F 'initializer' init.log
test "$("$exe" 3)" = 178
