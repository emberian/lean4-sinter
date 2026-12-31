rm -rf .lake
lake build

for f in LeanCheckerTests/*.lean; do
    module="LeanCheckerTests.$(basename "$f" .lean)"
    # Check for --fresh mode test
    if [[ -f "$f.fresh" ]]; then
        capture_only "$f" \
          lake env leanchecker --fresh "$module"
        check_out_file
        check_exit_is_fail
    # Check for normal mode test
    elif [[ -f "$f.out.expected" ]]; then
        # Expect failure with specific output
        capture_only "$f" \
          lake env leanchecker "$module"
        check_out_file
        check_exit_is_fail
    else
        # No expected output files - expect success (exit 0)
        run lake env leanchecker "$module"
    fi

    if [[ -f "$f.export" ]]; then
        export_file="$TMP_DIR/$module.jsonl"
        export_err="$TMP_DIR/$module.err"
        lake env leanexport "$module" -- $(cat "$f.export") > "$export_file" 2> "$export_err"
        if [[ -s "$export_err" ]]; then
            cat "$export_err"
            fail "leanexport failed for $module"
        fi

        capture_only "$f.export" \
          lake env leanchecker --from-export "$export_file"
        check_out_file
        if grep -q "accepts the solution" "$f.export.out.produced"; then
            check_exit_is_success
        else
            check_exit_is_fail
        fi
    fi
done

# Use the same serialized input in both modes. A crash is not a rejection.
run lean --run ForgeReplay.lean "$TMP_DIR"
(
    export LEAN_PATH="$TMP_DIR"
    for threads in 1 8; do
        export LEAN_NUM_THREADS=$threads
        leanchecker --fresh GoodBodies || exit 1
        leanchecker --fresh GoodInduct || exit 1
        leanchecker --fresh GoodWide || exit 1
        for mod in BadOrder BadUnusedArg BadDef DefCycle BadHeader DuplicateLevel BadCtor BadRec \
            SelfProof ProofCycle UnfoldCycle NonProp WrongProof BadLevel BadOpaque SelfOpaque TwoErrors; do
            log="$TMP_DIR/$mod.$threads"
            status=0
            leanchecker --fresh "$mod" > "$log" 2>&1 || status=$?
            test "$status" = 1 || exit 1
            case "$mod" in
                BadCtor) grep -q 'Invalid constructor ReplayUnit.mk' "$log" || exit 1 ;;
                BadRec)  grep -q 'Invalid recursor ReplayUnit.rec' "$log" || exit 1 ;;
                *) grep -q "while replaying declaration '" "$log" || exit 1 ;;
            esac
            if [[ $threads != 1 ]]; then
                diff -u "$TMP_DIR/$mod.1" "$log" || exit 1
            fi
        done
        grep -q "declaration 'earlier'" "$TMP_DIR/TwoErrors.$threads" || exit 1
    done
) || fail "replay body checks failed"

(
    export LEAN_PATH="$TMP_DIR" LEAN_NUM_THREADS=4
    test_file="$PWD/ConcurrentReplay.lean"
    # A relinked release keeps its matching Replay interface next to the checker objects.
    obj=$(lean --print-prefix)/obj
    if [[ -f "$obj/LeanChecker.setup.json" ]]; then
        cd "$obj"
        lean --setup LeanChecker.setup.json --run "$test_file"
    else
        lean --run "$test_file"
    fi
) || fail "concurrent fresh replay failed"
