#!/usr/bin/env bash
source ../common.sh
[[ $UNAME == Linux ]] || exit 0
LAKE="$LAKE" bash zygote.sh
LAKE="$LAKE" bash planner.sh

mkdir -p work
dir=$(mktemp -d "$PWD/work/test.XXXXXXXX")
cp ../buildArgs/{Hello.lean,Main.lean,lakefile.lean} "$dir"
cd "$dir"
chmod u+w Hello.lean lakefile.lean
cat > worker <<'WORKER'
#!/usr/bin/env bash
set -eu
[[ $1 == compile-olean ]] || exit 1
echo attempt >> attempts
[[ $2 == --lib-list && -s $3 ]]
grep -q '/lib/lean/Init.olean$' "$3"
[[ $4 == */Hello.olean && -s $4 && $5 == */Main.olean && -s $5 ]]
[[ " $* " == *" --jobs 2 "* && " $* " == *" --allow-partial "* && " $* " == *" --exe "* ]]
while [[ $1 != -o ]]; do shift; done
printf '#!/bin/sh\necho direct\n' > "$2"
chmod +x "$2"
[[ ! -f refuse ]] || exit 23
WORKER
chmod +x worker
export LEAN_SINTER_WORKER="$PWD/worker" LEAN_NUM_THREADS=2
exe=.lake/build/bin/hello

test_run build hello
test_cmd_out direct "$exe"
test_exp -z "$(find .lake/build -name '*.c.o*' -print)"
test_run build hello --no-build
test_exp "$(wc -l < attempts)" -eq 1

# A changed import invalidates the executable even when Main.lean is unchanged.
echo 'def other := 42' >> Hello.lean
touch refuse
test_out 'falling back' -v build hello
test_exp "$(wc -l < attempts)" -eq 2
test_cmd_out 'Hello, world!' "$exe"
test_run build hello --no-build

rm refuse
LAKE_SINTER_BACKEND=off test_run build hello
test_cmd_out 'Hello, world!' "$exe"
test_exp "$(wc -l < attempts)" -eq 2
test_run build hello
test_cmd_out direct "$exe"
test_exp "$(wc -l < attempts)" -eq 3

# Replacing the worker at the same path invalidates the executable.
echo '# new worker' >> worker
test_run build hello
test_exp "$(wc -l < attempts)" -eq 4

# A missing worker and explicit link options both require the normal linker.
LEAN_SINTER_WORKER="$PWD/missing" test_run build hello
test_cmd_out 'Hello, world!' "$exe"
test_run -R -KlinkArgs=-s build hello
test_cmd_out 'Hello, world!' "$exe"
test_exp "$(wc -l < attempts)" -eq 4

cp Main.lean Interpreted.lean
cat >> lakefile.lean <<'LEAN'

lean_exe interpreted where
  root := `Interpreted
  supportInterpreter := true
LEAN
test_run -R build interpreted
test_cmd_out 'Hello, world!' .lake/build/bin/interpreted
test_exp "$(wc -l < attempts)" -eq 4

# A module build produces a self-contained object. Consumers read its header.
if [[ $(uname -m) == x86_64 ]]; then
(
  mkdir separate
  cd separate
  cat > lakefile.toml <<'TOML'
name = "separate"
[[lean_lib]]
name = "Lib"
[[lean_exe]]
name = "separate"
root = "Main"
TOML
  mkdir Lib
  echo 'def scale (x : Nat) := Nat.mul x 3' > Lib/Base.lean
  printf 'import Lib.Base\ndef step (x : Nat) := scale x\n' > Lib.lean
  printf 'import Lib\ndef main : IO UInt32 := pure 42\n' > Main.lean
  cat > worker <<'WORKER'
#!/usr/bin/env bash
set -eu
echo "$*" >> calls
case "$1" in
  compile-mod)
    [[ $2 == */Base.olean || " $* " == *" --deps "* ]]
    if [[ $2 == */Main.olean ]]; then
      [[ " $* " == *"/Lib.sinter.o "* && " $* " == *"/Base.sinter.o "* ]]
      [[ ! -e refuse-module ]] || exit 2
    fi
    while [[ $1 != -o ]]; do shift; done
    [[ $2 == *.sinter.o ]]
    printf 'SINTMOD1' > "$2"
    ;;
  link-mods)
    [[ $2 == */Base.sinter.o && $3 == */Lib.sinter.o && $4 == */Main.sinter.o ]]
    [[ $5 == --entry && $6 == main && $7 == -o ]]
    printf '#!/bin/sh\necho linked\n' > "$8"
    [[ ! -e refuse-link ]] || exit 3
    ;;
  compile-olean)
    while [[ $1 != -o ]]; do shift; done
    printf '#!/bin/sh\necho whole\n' > "$2"
    ;;
  *) exit 1 ;;
esac
WORKER
  chmod +x worker
  export LEAN_SINTER_WORKER="$PWD/worker"
  exe=.lake/build/bin/separate
  # Fresh builds with no cached `.sinter.o` artifacts go straight to compile-olean.
  test_run build separate
  test_cmd_out whole "$exe"
  test_exp "$(grep -c '^compile-mod ' calls)" -eq 0
  test_exp "$(grep -c '^compile-olean ' calls)" -eq 1
  : > calls
  rm -f "$exe" "$exe.trace"

  LAKE_SINTER_SEPARATE=on test_run build separate
  test_cmd_out linked "$exe"
  test_exp -s .lake/build/ir/Lib/Base.sinter.o.trace
  test_exp "$(grep -c '^compile-mod ' calls)" -eq 3
  test_run build +Lib.Base:sinter.o separate --no-build
  test_run build separate
  test_exp "$(wc -l < calls)" -eq 4

  # Only Main changes. Cached `.sinter.o` artifacts enable default incremental link-mods.
  sed_i 's/pure 42/pure 43/' Main.lean
  test_run build separate
  test_exp "$(grep -c '^compile-mod ' calls)" -eq 4
  test_exp "$(grep -c '^link-mods ' calls)" -eq 2

  touch refuse-link
  sed_i 's/pure 43/pure 44/' Main.lean
  test_run build separate
  test_cmd_out whole "$exe"
  test_run build separate --no-build
  test_exp "$(grep -c '^compile-olean ' calls)" -eq 1
  rm refuse-link
  touch refuse-module
  sed_i 's/pure 44/pure 45/' Main.lean
  test_run build separate
  test_cmd_out whole "$exe"
  test_exp "$(grep -c '^link-mods ' calls)" -eq 3
  test_exp "$(grep -c '^compile-olean ' calls)" -eq 2
  rm refuse-module
  echo '# replaced' >> worker
  : > calls
  test_run build separate
  test_exp "$(grep -c '^compile-mod ' calls)" -eq 3
  test_cmd_out linked "$exe"

  # The launcher resolves the plugin beside the real worker. Only an explicit
  # unsupported result is reusable, even when ordinary errors share its status.
  mkdir bin
  cat > bin/worker <<'WORKER'
#!/usr/bin/env bash
[[ $1 == compile-ir ]] || exit 2
exec "$(dirname "$(realpath "$0")")/sinter-ir-plugin" "$@"
WORKER
  cat > bin/sinter-ir-plugin <<'PLUGIN'
#!/usr/bin/env bash
echo "$*" >> plugins
[[ -e transient ]] || echo SINTER_UNSUPPORTED_PLUGIN_V1
exit 1
PLUGIN
  chmod +x bin/*
  ln -s bin/worker launcher
  export LEAN_SINTER_WORKER="$PWD/launcher"
  touch transient
  test_run build +Lib.Base:dynlib
  rm transient
  test_run build +Lib.Base:dynlib
  test_exp "$(wc -l < plugins)" -eq 2
  test_run build +Lib.Base:dynlib
  test_exp "$(wc -l < plugins)" -eq 2
  sed_i 's/x 3/x 4/' Lib/Base.lean
  test_run build +Lib.Base:dynlib
  test_exp "$(wc -l < plugins)" -eq 3
  echo '# replaced plugin' >> bin/sinter-ir-plugin
  test_run build +Lib.Base:dynlib
  test_exp "$(wc -l < plugins)" -eq 4
  echo '# replaced launcher' >> bin/worker
  test_run build +Lib.Base:dynlib
  test_exp "$(wc -l < plugins)" -eq 5
)
fi

# Exercise the installed native worker when testing a Sinter toolchain.
unset LEAN_SINTER_WORKER
sysroot=$("$LAKE" env lean --print-prefix)
[[ -x $sysroot/providers/bin/sinterc && $(uname -m) == x86_64 ]] || exit 0
# The session runs real builds, rechecks both the worker and its inputs,
# and stays usable after a malformed request or a compilation failure.
(
  mkdir batch
  cd batch
  cp ../lakefile.lean ../Main.lean .
  echo 'def hello := "one"' > Hello.lean
  export LEAN_SINTER_WORKER="$PWD/worker" LEAN_SINTER_ZYGOTE_TRACE=1
  export actual="$sysroot/providers/bin/sinterc"
  cat > worker <<'WORKER'
#!/usr/bin/env bash
set -eu
if [[ $1 == batch ]]; then echo start >> starts; fi
exec "$actual" "$@"
WORKER
  chmod +x worker
  coproc builds { exec "$LAKE" build-batch -v hello 2>batch.log; }
  pid=$builds_PID
  input=${builds[1]}
  output=${builds[0]}
  reply() {
    printf '%s\n' "$1" >&"$input"
    read -r -t 60 line <&"$output" || { tail -30 batch.log; return 1; }
    [[ $line == "$2" ]] || { echo "got $line, expected $2"; tail -30 batch.log; return 1; }
  }
  expect() {
    reply build OK
    [[ $("$exe") == "Hello, $1!" ]]
  }
  reply unknown 'ERR 2'
  expect one
  expect one
  echo 'def hello := "two"' > Hello.lean
  expect two
  echo '#check missingBatchName' >> Main.lean
  reply build 'ERR 1'
  grep -q missingBatchName batch.log
  cp ../Main.lean .
  echo 'def hello := "three"' > Hello.lean
  expect three
  [[ $(wc -l < starts) -eq 1 ]]
  # Replace the launcher at its existing path and preserve the old mtime.
  cp worker next
  echo '# changed' >> next
  touch -r worker next
  mv next worker
  expect three
  [[ $(wc -l < starts) -eq 2 ]]
  # Compiler refusals keep the protocol alive. Both the object build
  # and the whole-program fallback see the same process.
  cat > next <<'WORKER'
#!/usr/bin/env bash
set -eu
echo "$1" >> refused
[[ $1 == batch ]] || exit 23
while IFS= read -r request; do echo 'ERR 1'; done
WORKER
  chmod +x next
  mv next worker
  echo 'def hello := "four"' > Hello.lean
  expect four
  grep -q 'falling back to leanc' batch.log
  [[ $(cat refused) == batch ]]
  # An invalid reply triggers a fresh, one-shot request.
  cat > next <<'WORKER'
#!/usr/bin/env bash
if [[ $1 == batch ]]; then
  read -r request
  echo 'OK invalid'
  exit 0
fi
echo "$1" >> retries
exec "$actual" "$@"
WORKER
  chmod +x next
  mv next worker
  echo 'def hello := "five"' > Hello.lean
  expect five
  grep -Eq '^(link-mods|compile-olean)$' retries
  [[ $(grep -c '^sinter-zygote: mapped ' batch.log) -eq 1 ]]
  exec {input}>&-
  status=0
  wait "$pid" || status=$?
  [[ $status == 1 ]]
)

mkdir plugins
cd plugins
cat > lakefile.toml <<'TOML'
name = "plugins"
precompileModules = true
defaultTargets = ["Direct"]
[[lean_lib]]
name = "Direct"
[[lean_lib]]
name = "Foreign"
TOML
mkdir Direct
cat > Direct/Math.lean <<'LEAN'
module
/-! Check raw and owning entries in a split IR file. -/
public def bump (x : UInt32) : UInt32 := x + 2
public def double (x : Nat) : Nat := x + x
LEAN
cat > Direct.lean <<'LEAN'
import Direct.Math
/-! Force automatic precompilation and exercise native imports. -/
#eval bump 40
def shift (x : UInt64) : UInt64 := x + 1
LEAN
cat > Use.lean <<'LEAN'
/-! Use only native exports. No imported IR is available to the interpreter. -/
@[extern "lp_plugins_bump"] opaque bump (x : UInt32) : UInt32
@[extern "lp_plugins_shift"] opaque shift (x : UInt64) : UInt64
@[extern "lp_plugins_double"] opaque double (x : @& Nat) : Nat
#eval (bump 40, shift 41, double 21, double (2^70))
LEAN
cat > Foreign.lean <<'LEAN'
/-! A runtime C extern must use the ordinary compiler. -/
@[extern "lean_nat_big_add"] opaque bigAdd (x y : @& Nat) : Nat
LEAN
cat > UseForeign.lean <<'LEAN'
import Foreign
/-! Exercise the fallback library on boxed large integers. -/
#eval bigAdd (2^70) 1
LEAN
cat > count-cc <<'SH'
#!/usr/bin/env bash
echo "$*" >> "$CC_LOG"
unset LEAN_CC
exec "$REAL_CC" "$@"
SH
chmod +x count-cc
export CC_LOG="$PWD/cc.log" REAL_CC="$sysroot/bin/leanc" LEAN_CC="$PWD/count-cc"
: > cc.log
lake_out -v build
grep -q 'compile-ir --plugin' produced.out
test_run build +Direct:dynlib
test_exp ! -s cc.log
test_exp -z "$(find .lake/build -name '*.c.o*' -print)"
test_run build +Direct:dynlib --no-build
math=$(find .lake/build -name '*Direct_Math.so')
direct=$(find .lake/build -name '*Direct.so')
test_exp -s "$math"
test_exp -s "$direct"
nm -D --defined-only "$math" > symbols
grep -Eq ' T initialize_.*Direct_Math$' symbols
grep -Eq ' T l(p_[[:alnum:]_]+)?_bump$' symbols
grep -Eq ' T l(p_[[:alnum:]_]+)?_bump___boxed$' symbols
echo '{"name":"Use","package":"plugins","isModule":false,"importArts":{},"dynlibs":[],"plugins":[],"options":{}}' > Use.setup.json
run_loaded() {
  LEAN_PATH=.lake/build/lib/lean "$sysroot/bin/lean" --load-dynlib="$math" --load-dynlib="$direct" --setup Use.setup.json Use.lean
}
run_loaded > direct.out
grep -Fq '(42, 42, 42, 2361183241434822606848)' direct.out
lake_out -v build +Foreign:dynlib
grep -q 'falling back to leanc' produced.out
grep -q 'Foreign.c' cc.log
foreign=$(find .lake/build -name '*Foreign.so')
LEAN_PATH=.lake/build/lib/lean test_cmd_out 1180591620717411303425 "$sysroot/bin/lean" --load-dynlib="$foreign" UseForeign.lean
LAKE_SINTER_BACKEND=off test_run build +Direct:dynlib
grep -q 'Math.c' cc.log
run_loaded > stock.out
test_cmd diff -u stock.out direct.out
