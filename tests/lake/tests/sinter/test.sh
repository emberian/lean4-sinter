#!/usr/bin/env bash
source ../common.sh
[[ $UNAME == Linux ]] || exit 0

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
