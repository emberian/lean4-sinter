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
# An ordinary up-to-date build should never initialize the compiler.
grep -q 'sinter-zygote: mapped ' first.log
"$lake" build -v > current.log 2>&1
if grep -qE 'sinter-zygote: (mapped|fork) ' current.log; then
    cat current.log
    exit 1
fi
echo 'def a := 43' > A.lean
"$lake" build -v > changed.log 2>&1
# Toolchain imports are preloaded once before accepting jobs so all forks start warm.
awk '/sinter-zygote: mapped / { mapped = 1 }
     /sinter-zygote: fork / { forked = 1; if (!mapped) exit 1 }
     END { if (!mapped || !forked) exit 1 }' changed.log
grep -q '45' changed.log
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

# Keep one build server alive across setup changes and artifact replacements.
export LEAN_PATH="$PWD/shadow:$PWD"
unset LAKE_SINTER_SHARED_INIT_PATH
export LAKE_SINTER_CHECKPOINTS=on
lean="$root/bin/lean"
client="$root/bin/lean-sinter-client"
# Closing Lake's control pipe while idle must release the listener.
coproc idle { LEAN_SINTER_LAKE=1 exec "$lean" --sinter-zygote "$dir/idle" --preload-imports Init 2>idle.log; }
idle_pid=$idle_PID
read -r ready <&"${idle[0]}"
test "$ready" = READY
test -S "$dir/idle"
input=${idle[1]}
exec {input}>&-
wait "$idle_pid"
test ! -e "$dir/idle"
test ! -s idle.log

coproc server { exec "$lean" --sinter-zygote "$dir/socket" --preload-imports Init 2>server.log; }
pid=$server_PID
trap 'kill "$pid" 2>/dev/null || true; rm -rf "$dir"' EXIT
read -r ready <&"${server[0]}"
test "$ready" = READY
compile() {
    "$client" "$dir/socket" "$lean" "$1.lean" -o "$1.olean" --setup "$1.json" "${@:2}"
}
setup() {
    printf '{"name":"%s","isModule":false,"options":{%s},"plugins":[],"dynlibs":[],"importArts":{%s}}\n' \
        "$1" "${2-}" "${3-}" > "$1.json"
}
echo 'def base := 10' > Base.lean
"$lean" Base.lean -o Base.olean
echo 'import Base' > Hub.lean
"$lean" Hub.lean -o Hub.olean
for mod in Left Right; do
    setup "$mod"
    printf 'import Hub\nprivate def val := base\n#eval val\n' > "$mod.lean"
    test "$(compile "$mod")" = 10
    "$lean" "$mod.lean" --setup "$mod.json" -o fresh.olean >/dev/null
    cmp "$mod.olean" fresh.olean
done
test "$(grep -c 'checkpoint finalized' server.log)" -eq 1
grep -q 'checkpoint hit' server.log
grep -q 'sinter-zygote: prefix hit' server.log
# Options outside the ordinary Lake command take the direct path.
test "$(compile Right -t0)" = 10
test "$(grep -c 'checkpoint hit' server.log)" -eq 1
echo 'def base := 20' > Base.lean
"$lean" Base.lean -o new.olean
touch -r Base.olean new.olean
mv new.olean Base.olean
test "$(compile Right)" = 20
grep -q 'checkpoint stale' server.log
# The old files can stay intact while resolution of their package root changes.
test "$(compile Left)" = 20
mkdir shadow
echo 'def base := 30' > Base.lean
"$lean" Base.lean -o shadow/Base.olean
test "$(compile Left)" = 30
test "$(grep -c 'checkpoint stale' server.log)" -eq 2
setup Right '"autoImplicit":false'
echo 'def hidden (x : α) := x' >> Right.lean
if compile Right > opts.log 2>&1; then exit 1; fi
grep -q 'α' opts.log
setup Right '' '"Base":[["absent.olean"],[]]'
if compile Right > missing.log 2>&1; then exit 1; fi
grep -q 'absent.olean' missing.log

# A prefix must yield to a changed package root or explicit import artifact.
# Leave the toolchain intact while shadowing one of its dependencies.
setup Override '' '"Init.Prelude":[["replaced.olean"],[]]'
echo 'def overrideCheck := 1' > Override.lean
if compile Override > replaced.log 2>&1; then exit 1; fi
grep -q 'replaced.olean' replaced.log
mkdir shadow/Init
setup Override
if compile Override -t0 > shadowed.log 2>&1; then exit 1; fi
grep -q 'Init.olean' shadowed.log
rmdir shadow/Init
compile Override -t0

# Split modules include server, private and IR dependencies.
printf 'module\npublic def part := 7\n' > Split.lean
"$lean" Split.lean -o Split.olean
setup ReadPart
printf 'import Split\n#eval part\n' > ReadPart.lean
test "$(compile ReadPart)" = 7
touch Split.ir
test "$(compile ReadPart)" = 7
test "$(grep -c 'checkpoint stale' server.log)" -eq 3

# An imported initializer has per-process effects and can require libuv.
cat > Active.lean <<'LEAN'
initialize do
  let out ← IO.Process.output {cmd := "/bin/echo", args := #["ran"]}
  IO.FS.withFile "effects" .append fun h => h.putStr out.stdout
LEAN
"$lean" Active.lean -o Active.olean
: > effects
for mod in One Two; do
    setup "$mod"
    echo 'import Active' > "$mod.lean"
    compile "$mod"
done
test "$(wc -l < effects)" -eq 2
grep -q 'checkpoint deferred' server.log
kill "$pid"
wait "$pid"
trap 'rm -rf "$dir"' EXIT
test ! -e "$dir/socket"

# Exercise longest shared import-prefix trie checkpoints in auto mode.
export LAKE_SINTER_CHECKPOINTS=auto
coproc trie { exec "$lean" --sinter-zygote "$dir/trie.sock" --preload-imports Init 2>trie.log; }
tpid=$trie_PID
trap 'kill "$tpid" 2>/dev/null || true; rm -rf "$dir"' EXIT
read -r ready <&"${trie[0]}"
test "$ready" = READY
tcompile() {
    "$client" "$dir/trie.sock" "$lean" "$1.lean" -o "$1.olean" --setup "$1.json" "${@:2}"
}
tsetup() {
    printf '{"name":"%s","isModule":%s,"options":{%s},"plugins":[],"dynlibs":[],"importArts":{%s}}\n' \
        "$1" "${2-false}" "${3-}" "${4-}" > "$1.json"
}

echo 'def proot := 100' > PRoot.lean
"$lean" PRoot.lean -o PRoot.olean
printf 'import PRoot\ndef pbase := 10\n' > PBase.lean
"$lean" PBase.lean -o PBase.olean
printf 'import PBase\ndef pmid := 20\n' > PMid.lean
"$lean" PMid.lean -o PMid.olean
printf 'import PMid\ndef pdeep := 3\n' > PDeep.lean
"$lean" PDeep.lean -o PDeep.olean
echo 'def extraA := 1' > ExtraA.lean
"$lean" ExtraA.lean -o ExtraA.olean
echo 'def extraB := 2' > ExtraB.lean
"$lean" ExtraB.lean -o ExtraB.olean
echo 'def extraC := 3' > ExtraC.lean
"$lean" ExtraC.lean -o ExtraC.olean
echo 'def extraD := 4' > ExtraD.lean
"$lean" ExtraD.lean -o ExtraD.olean
echo 'def extraE := 5' > ExtraE.lean
"$lean" ExtraE.lean -o ExtraE.olean

# Diverging siblings share [Init, meta Init, PBase, PMid] (prefix 4/5).
for pair in "SibA:ExtraA:extraA:131" "SibB:ExtraB:extraB:132" "SibC:ExtraC:extraC:133"; do
    IFS=: read -r mod dep sym expected <<< "$pair"
    tsetup "$mod"
    printf 'import PBase\nimport PMid\nimport %s\nprivate def val := proot + pbase + pmid + %s\n#eval val\n' \
        "$dep" "$sym" > "$mod.lean"
    test "$(tcompile "$mod")" = "$expected"
    "$lean" "$mod.lean" --setup "$mod.json" -o fresh.olean >/dev/null
    cmp "$mod.olean" fresh.olean
done
grep -q 'checkpoint prefix ' trie.log
grep -q 'trie-prefix hit .* 4/5' trie.log

# Deeper siblings extend the cached prefix via cascading parent-child fork (+delta, prefix 5/6).
for pair in "DeepA:ExtraA:extraA:134" "DeepB:ExtraB:extraB:135" "DeepC:ExtraC:extraC:136"; do
    IFS=: read -r mod dep sym expected <<< "$pair"
    tsetup "$mod"
    printf 'import PBase\nimport PMid\nimport PDeep\nimport %s\nprivate def val := proot + pbase + pmid + pdeep + %s\n#eval val\n' \
        "$dep" "$sym" > "$mod.lean"
    test "$(tcompile "$mod")" = "$expected"
    "$lean" "$mod.lean" --setup "$mod.json" -o fresh.olean >/dev/null
    cmp "$mod.olean" fresh.olean
done
grep -q 'delta)' trie.log
grep -q 'trie-prefix hit .* 5/6' trie.log

# A transitive importArts override must miss without retiring the healthy prefix checkpoint.
hits_before=$(grep -c 'trie-prefix hit .* 5/6' trie.log)
tsetup DeepC false '' '"PRoot":[["absent.olean"],[]]'
if tcompile DeepC > trie-missing.log 2>&1; then exit 1; fi
grep -q 'absent.olean' trie-missing.log
tsetup DeepD
printf 'import PBase\nimport PMid\nimport PDeep\nimport ExtraD\nprivate def val := proot + pbase + pmid + pdeep + extraD\n#eval val\n' > DeepD.lean
test "$(tcompile DeepD)" = 137
test "$(grep -c 'trie-prefix hit .* 5/6' trie.log)" -gt "$hits_before"

# Replacing a transitive .olean with preserved mtime invalidates the prefix checkpoint.
echo 'def proot := 200' > PRoot.lean
"$lean" PRoot.lean -o new-proot.olean
touch -r PRoot.olean new-proot.olean
mv new-proot.olean PRoot.olean
tsetup DeepE
printf 'import PBase\nimport PMid\nimport PDeep\nimport ExtraE\nprivate def val := proot + pbase + pmid + pdeep + extraE\n#eval val\n' > DeepE.lean
test "$(tcompile DeepE)" = 238
grep -q 'checkpoint stale' trie.log

# Module-system (.exported) prefix checkpoints preserve byte-for-byte determinism across all parts.
mod_hits_before=$(grep -c 'trie-prefix hit .* 4/5' trie.log)
printf 'module\npublic def mbase := 50\n' > MBase.lean
"$lean" MBase.lean -o MBase.olean
printf 'module\npublic import MBase\npublic def mmid := 5\n' > MMid.lean
"$lean" MMid.lean -o MMid.olean
printf 'module\npublic def mext1 := 1\n' > MExt1.lean
"$lean" MExt1.lean -o MExt1.olean
printf 'module\npublic def mext2 := 2\n' > MExt2.lean
"$lean" MExt2.lean -o MExt2.olean
printf 'module\npublic def mext3 := 3\n' > MExt3.lean
"$lean" MExt3.lean -o MExt3.olean
for pair in "MSib1:MExt1:mext1" "MSib2:MExt2:mext2" "MSib3:MExt3:mext3"; do
    IFS=: read -r mod dep sym <<< "$pair"
    tsetup "$mod" true
    printf 'module\npublic import MBase\npublic import MMid\npublic import %s\npublic def mv := mbase + mmid + %s\n' \
        "$dep" "$sym" > "$mod.lean"
    tcompile "$mod"
    "$lean" "$mod.lean" --setup "$mod.json" -o freshmod.olean >/dev/null
    cmp "$mod.olean" freshmod.olean
    cmp "$mod.olean.server" freshmod.olean.server
    cmp "$mod.olean.private" freshmod.olean.private
done
test "$(grep -c 'trie-prefix hit .* 4/5' trie.log)" -ge $((mod_hits_before + 2))

kill "$tpid"
wait "$tpid"
trap 'rm -rf "$dir"' EXIT
test ! -e "$dir/trie.sock"
