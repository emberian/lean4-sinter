#!/usr/bin/env bash
# Exercise a release installation with its private compiler and client.
set -euo pipefail
lake=${LAKE:-lake}
root=$("$lake" env lean --print-prefix)
[[ $(uname -s) == Linux && -x $root/bin/lean4-sinter ]] || exit 0
test -x "$root/bin/lean-sinter-client"
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
cd "$dir"
cat > lakefile.toml <<'TOML'
name = "jobs"
defaultTargets = ["A", "B", "C", "D"]
[[lean_lib]]
name = "A"
[[lean_lib]]
name = "B"
[[lean_lib]]
name = "C"
[[lean_lib]]
name = "D"
[[lean_lib]]
name = "Foreign"
[[lean_lib]]
name = "Later"
[lean_lib.leanOptions]
compiler.postponeCompile = true
TOML
echo 'def a := 40' > A.lean
printf 'import A\n#eval a + 2\n' > B.lean
printf 'module\npublic import Std.Data.HashMap\npublic def c := 3\n' > C.lean
printf 'prelude\nimport Init.Prelude\ndef d : Nat := Nat.zero\n' > D.lean
echo '@[extern "lean_nat_big_add"] opaque bigAdd (x y : @& Nat) : Nat' > Foreign.lean
printf 'module\npublic def delayed := 1\n' > Later.lean
export LEAN_SINTER_ZYGOTE_TRACE=1
"$lake" build -v > first.log 2>&1
grep -q 'sinter-zygote: fork' first.log
grep -q '42' first.log
test -s .lake/build/lib/lean/C.ir
test -s .lake/build/lib/lean/C.ir.sig
test -z "$(find .lake/build -name '*.c')"
"$lake" build --no-build
"$lake" build +C:ltar
test ! -e .lake/build/ir/C.c
if "$lake" build +A:c --no-build > absent.log 2>&1; then exit 1; fi
grep -q 'A:c' absent.log
"$lake" build +A:c +C:o
test -s .lake/build/ir/A.c
test -s .lake/build/ir/C.c
"$lake" build +A:c +C:o --no-build
"$lake" build +Later:ir +Later:c
test -s .lake/build/lib/lean/Later.ir
test -s .lake/build/ir/Later.c
"$lake" build +Foreign:olean
test ! -e .lake/build/ir/Foreign.c
"$lake" build +Foreign:dynlib
test -s .lake/build/ir/Foreign.c
"$lake" build +Foreign:dynlib --no-build
echo 'def a := 41' > A.lean
"$lake" build +A:c
cp .lake/build/ir/A.c lazy.c
"$lake" clean
LAKE_SINTER_BACKEND=off "$lake" build +A:c
cmp lazy.c .lake/build/ir/A.c
echo '#check missingJobDeclaration' >> B.lean
if "$lake" build B > failed.log 2>&1; then exit 1; fi
grep -q 'missingJobDeclaration' failed.log
