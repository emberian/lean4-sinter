# `lean4-sinter` (`v4.37.1`)

**`lean4-sinter`** is a drop-in Lean `v4.37.1` (`6be762c4573d467cf3159beda61a8e74cc269a36`) toolchain fork that wires [**Sinter**](https://github.com/emberian/sinter)—a zero-C, machine-checked native compiler written in Lean 4—into Lean's kernel conversion checker (`type_checker.cpp`), Lean's metaprogramming/tactic IR interpreter (`ir_interpreter.cpp`), and standalone `leanchecker --fresh`.

Unmodified Lean 4 projects build with **`0` source edits, `0` extra compiler flags, `0` `clang`/`ld` subprocesses, and `0` `_native.native_decide.ax` trust-escape axioms**, emitting standard `.olean` files accepted byte-for-byte by stock Lean `v4.37.1` and independent kernel checkers.

---

## Drop `lean4-sinter` Into `elan` (Used by Default on `lake build`)

### 1. One-Command Linux x86-64 Toolchain Build & `elan` Registration

From a [**Sinter**](https://github.com/emberian/sinter) checkout (with stock `leanprover/lean4:v4.37.1` installed via `elan`):

```sh
# 1. Build Sinter's zero-C compiler/decision worker and in-process metaprogram JIT plugin:
lake build sinterc libsinter_meta_jit

# 2. Relink a complete v4.37.1 toolchain (lean, lake, leanchecker) against this repository's 4 changed C++ files:
LEAN_SRC=/path/to/lean4-sinter \
LIBCXX_HEADERS=/usr/lib/llvm-19/include/c++/v1 \
  bash host/build-lean4-sinter.sh "$HOME/.toolchains/lean4-sinter"

# 3. Link into elan:
elan toolchain link lean4-sinter "$HOME/.toolchains/lean4-sinter"
```

### 2. Use by Default in Any Project (or Set as Your Global Default)

- **Per-command (zero repo edits):**
  ```sh
  lake +lean4-sinter build
  lean +lean4-sinter MyProof.lean
  "$HOME/.toolchains/lean4-sinter/bin/leanchecker" --fresh MyProject.Root
  ```
- **Per-project (`lean-toolchain`):** write `lean4-sinter` into `lean-toolchain` so plain `lake build` and editor LSP sessions use `lean4-sinter` automatically.
- **System-wide default:** `elan default lean4-sinter`.

---

## What `lean4-sinter` Changes Over Stock Lean `v4.37.1`

The entire patch touches **four surgical C++ files** (`src/kernel/sinter_bool.h`, `src/kernel/type_checker.cpp`, `src/library/ir_interpreter.cpp`, and `src/library/module.cpp`) and fails closed to stock Lean `v4.37.1` on every unsupported construct:

### 1. Kernel Closed-Boolean & Open-Term NbE Conversion (`src/kernel/type_checker.cpp`, `src/kernel/sinter_bool.h`)
- **Closed Boolean `is_def_eq` (`by decide` / `decide +kernel`)**: When a ground Boolean comparison against `Bool.true` or `Bool.false` exceeds the fast local `whnf_core` probe (`LEAN_SINTER_FUEL`, default `512` in `lean` and `65536` in `leanchecker --fresh`), the kernel audits the transitive dependency cone (rejecting custom axioms and unsafe/opaque escapes), streams a compact `MACHKENV` delta frame to a resident `sinterc decide-worker`, prunes proof-irrelevant `Sort 0` subterms (`ConePrune`), and executes demand-compiled x86-64 lazy SSA stencils (`Sinter/Jit/Decision.lean` + `LazyStubJit.lean`).
- **Open-Term Dependent Conversion (`OpenNbe`)**: When a reducible conversion pair `(lhs, rhs)` contains free local variables (`fvar`s) or universe parameters (`univ_param`s) and exceeds the fast probe, the kernel quotes both operands losslessly into an isolated open-conversion channel (`Sinter/Jit/OpenDecision.lean`). The worker reduces concrete prefixes natively and compares complete normal-form readbacks via `OpenNbe.checkDefEq` (`openNbe_defEq_sound`), replying `R2=` only on witnessed syntactic readback equality.
- **Two Explicit Trust Modes**:
  - **Default (Verified Prediction Mode)**: Kernel verification remains active; worker predictions never bypass kernel checking unless explicitly opted in.
  - **`LEAN_SINTER_TRUST_WORKER=1` (Worker-Settled Reflection Mode)**: Well-framed worker replies (`R20` / `R21` / `R2=`) settle the kernel conversion directly without re-running C++ tree WHNF, recording **only standard axioms** (`propext`, `Classical.choice`, `Quot.sound`). For high-assurance releases, replay emitted `.olean`s independently with stock `leanchecker --fresh`.

### 2. Zero-Tax Lazy `1..16`-Word Metaprogram & Tactic JIT (`src/library/ir_interpreter.cpp`)
- **Zero Cold-File Startup Tax**: `ir_interpreter.cpp` counts calls to `1..16`-parameter IR declarations in pure C++ and **defers loading `libsinter_meta_jit.so` until the first local or directly-imported function crosses 4 calls** (`threshold = 4`). Pure-proof modules that run no hot interpreted tactics perform **`0` `dlopen` calls** (`strace`-verified) and pay zero plugin initialization overhead.
- **Full `MetaM` / `TermElabM` / `TacticM` Arity & Ownership Fidelity**: Supports `1..16` register + stack word parameters (covering Lean 4's multi-parameter `MetaM`, `TermElabM`, and `TacticM` reader/state monad stacks), mid-loop On-Stack Replacement (OSR) on tail jumps, escaping partial applications (`pap` / `lean_apply_1..n`), `ST.Ref` (`mkRef`, `get`, `take`, `put`, `swap`), direct `libleanshared.so` C callouts, up to 128 linked procedures / 512 KiB per native image, and automatic caller retry when a callee publishes native code.

### 3. Standalone `leanchecker --fresh` & Compacted-Region Lifetime Hygiene (`src/library/module.cpp`)
- `host/build-lean4-sinter.sh` links a standalone `bin/leanchecker` directly against the Sinter-enabled kernel (rather than stock `libleanshared.so`), and `module.cpp` flushes resident worker caches under lock before `lean_compacted_region_free` unmaps `.olean` regions.

---

## Measured Speedups & Memory Reductions vs. Stock Lean `v4.37.1`

Every emitted `.olean` in the tables below carries `0` `native_decide` axioms and passes stock `leanchecker` replay (with byte-identical `.olean` SHA-256 hashes on all deterministic elaboration & tactic benchmarks).

### 1. Kernel Boolean `decide` & Open-Term Conversion

| Workload | Stock `lean` `v4.37.1` | `lean4-sinter` (`LEAN_SINTER_TRUST_WORKER=1`) | Speedup / Memory Delta |
|---|---:|---:|---|
| **`Sinter/Runtime/FixedPrefix.lean`** (`97` SSA WF goals) | `90.08 s` | **`1.98 s`** (`97 / 97` hits) | **`45.49×` faster** |
| **`IndexSweep.lean`** | — | All kernel hits | **`28.46×` faster, `7.46×` lower RSS** |
| **`Paged.lean`** | — | All kernel hits | **`24.78×` faster, `7.81×` lower RSS** |
| **`OpenTable.lean`** (2,048-row open `++ tail` conversion) | `1.662 s` | **`0.501 s`** (`12 / 12` `R2=` hits) | **`3.32×` faster**, identical `.olean` SHA-256 |
| **`OpenPositive.lean`** (12 open residual `fvar` prefix theorems) | `1.775 s` | **`0.611 s`** (`12 / 12` `R2=` hits) | **`2.91×` faster**, identical `.olean` SHA-256 |
| **DeepMind `formal-conjectures` `Erdos1141Prop 1722`** | OOM (`> 2.66 GB` RSS) | **`7.72 s` / `1.55 GB` RSS** | Completes with standard `{propext, Classical.choice, Quot.sound}` only |
| **`leanchecker --fresh`** (`Prefix.Allocator` / `Prefix.BigNat`) | `158.7 s / 2.49 GB` · `183.0 s / 2.93 GB` | **`148.7 s / 1.45 GB` · `154.1 s / 1.45 GB`** | **`1.07×–1.19×` faster**, **`1.72×–2.02×` lower peak RSS** across full ~180K-decl transitive import replay |

### 2. Zero-Flag Metaprogramming & Tactic Execution (`precompileModules = false`)

| Module | What Runs in `ir_interpreter.cpp` | Stock `v4.37.1` | `lean4-sinter` | Speedup & Artifact Check |
|---|---|---:|---:|---|
| **`Module.lean`** | 22-variable CNF SAT model-counting elaborator (`4.19M` assignments) | `1.984 s` | **`0.328 s`** | **`6.05×` faster**, identical `.olean` SHA-256 |
| **`Rewrite.lean`** | 48-round stateful `Lean.Expr` tree rewriter (`ST.Ref` + escaping closures, `3.15M` bvars) | `1.962 s` | **`0.508 s`** | **`3.86×` faster**, identical `.olean` SHA-256 |
| **`Subset.lean`** | 9-slot `TacticM`/`TermElabM` proof search applying 7-arg `lean_apply_n` continuation | `1.222 s` | **`0.425 s`** | **`2.87×` faster (`2.12×` 10-pair median)**, identical `.olean` SHA-256, `274 / 274` finalizers (`0` RC leaks) |
| **`Mathlib.Data.Bool.Basic`** | Cold Mathlib control (`0` hot interpreted tactics) | `0.778 s` | **`0.754 s`** | **`0` `dlopen`s** (`1.03×`), identical `.olean` SHA-256 |
| **`ForbiddenMatrix.MatrixOperations`** | Cold downstream Mathlib control (`0` hot interpreted tactics) | `0.653 s` | **`0.662 s`** | **`0` `dlopen`s** (`0.99×`), identical `.olean` SHA-256 |

---

## Configuration & Environment Variables

All hooks work out of the box when built with `host/build-lean4-sinter.sh`:

| Variable | Default | Meaning |
|---|---|---|
| `LEAN_SINTER_WORKER` | `<toolchain>/providers/bin/sinterc` | Path to `sinterc` for kernel `decide-worker` (`off` disables kernel worker) |
| `LEAN_SINTER_TRUST_WORKER` | unset (`0`) | Set `1` to allow `decide-worker` / `OpenDecision` replies to settle kernel conversions without C++ WHNF recomputation |
| `LEAN_SINTER_FUEL` | `512` (`lean`), `65536` (`leanchecker`) | Local `whnf_core` step probe before consulting `sinterc decide-worker` |
| `LEAN_SINTER_TRACE` | unset | Set `1` to log kernel worker hits, byte sizes, microseconds, and refusals to `stderr` |
| `LEAN_SINTER_DISABLE` | unset | Set `1` to disable automatic `libsinter_meta_jit.so` loading in `ir_interpreter.cpp` |
| `LEAN_SINTER_META_LIB` | `<toolchain>/lib/lean/libsinter_meta_jit.so` | Explicit override path for `libsinter_meta_jit.so` (also enables JIT on transitive-only callbacks) |
| `SINTER_META_TRACE` | unset | Set `1` to log per-declaration metaprogram JIT native compilations, fallbacks, and hit counts |

---

## Upstream Lean 4 Documentation & License

This repository forks [`leanprover/lean4`](https://github.com/leanprover/lean4) at tag [`v4.37.1`](https://github.com/leanprover/lean4/releases/tag/v4.37.1) under the Apache 2.0 License (see [LICENSE](LICENSE)).

- [Lean 4 Homepage](https://lean-lang.org) · [Language Reference](https://lean-lang.org/doc/reference/latest/) · [Building Lean from Source](doc/make/index.md)
- Companion zero-C compiler & verification repository: [**`emberian/sinter`**](https://github.com/emberian/sinter)
