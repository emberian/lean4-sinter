# Lean 4.37.1 with Sinter

Run `lake +sinter build` to compile supported Lean executables directly from their `.olean` files, accelerate large kernel conversions and compile hot metaprograms on demand. No project configuration or environment variables are required after installation.

## Install on Linux x86-64

Install `leanprover/lean4:v4.37.1` with elan. In a [Sinter checkout](https://github.com/emberian/sinter), set `LEAN_SRC` to this fork's source directory and adjust the libc++ headers path for your system. Use a new destination directory.

```sh
LEAN_SRC=/path/to/lean4-sinter \
LIBCXX_HEADERS=/usr/lib/llvm-19/include/c++/v1 \
  bash host/build-lean4-sinter.sh "$HOME/.toolchains/sinter"
elan toolchain link sinter "$HOME/.toolchains/sinter"
```

The installer needs Clang, libc++ headers, a C compiler and GNU binutils. It reuses `sinterc` and `libsinter_meta_jit.so` from `.lake/build` if both exist. Otherwise it builds them in a temporary directory, using `curl` and `sha256sum` to fetch and verify the ELF loader and native library sources from [Trjitt](https://github.com/emberian/trjitt/tree/d4705351543bee11a0c889a69591e6e75f63a284). For an offline installation, set `SINTER_TRJITT_SRC` to a checkout of that revision.

From a Lean project compatible with v4.37.1, run

```sh
lake +sinter build
lean +sinter MyProof.lean
```

The alias overrides the toolchain for one command. Leave the project's `lean-toolchain`, Lake configuration and source files unchanged. Keep the stock release installed because the new toolchain shares its headers, libraries and standard library modules.

## How Lake builds an executable

For an eligible `lean_exe`, [Lake](src/lake/Lake/Build/Executable.lean) collects the transitive workspace imports and the root `.olean` in entry-point order. It passes them to `sinterc compile-olean` with an index of the installed toolchain modules. A successful build places a static ELF in the package's binary directory, normally `.lake/build/bin`. No module object compilation or system link is scheduled for that executable.

Targets with `supportInterpreter`, custom link objects, libraries or link flags use the stock build. If the compiler declines a program, for example because of an unsupported C function, Lake discards the partial output and requests the normal object and link jobs. Run `lake +sinter -v build` to see the reason. Other targets and native precompilation can still require C tools.

## Kernel conversion and replay

**Kernel trust.** The installed `lean` accepts successful replies from its bundled `providers/bin/sinterc` for eligible conversions. An executable selected through `LEAN_SINTER_WORKER` can settle conversions only if it resolves to that provider. This makes the worker and its code generator part of the trusted base. A refusal or malformed reply returns control to Lean. Set `LEAN_SINTER_RECHECK=1` or `LEAN_SINTER_TRUST_WORKER=0` for full kernel reduction. For independent replay, run `lake +sinter env leanchecker --fresh MyProject.Root` with the module name from your project. The checker verifies replies by default.

The kernel first tries a bounded local reduction. For expensive comparisons against a Boolean literal, it checks the declaration dependencies and sends the closed expression to a resident `sinterc decide-worker`. Open expressions use a separate session that checks equality of both normal forms. Before Lean unmaps a module, it clears both workers' cached references.

## Metaprograms and tactics

The IR interpreter counts calls to functions with 1–16 arguments. A hot function in a local or directly imported module triggers loading of `libsinter_meta_jit.so` on the fourth call. Unsupported functions continue in the interpreter.

## Measured builds on Linux x86-64

The following measurements used unmodified packages, stock v4.37.1 and the `sinter` alias with [Sinter 30b3346](https://github.com/emberian/sinter/commit/30b334619d1d25dcf1c4af0343982299075b9727). Times are elapsed seconds on a shared machine. Each row uses the median of three fresh runs except the two `FixedPrefix` comparisons, each measured once per toolchain.

| Workload | Stock | Sinter |
|---|---:|---:|
| Lake `examples/deps/bar`, clean build of eight modules | 2.18 s | 2.11 s |
| `tests/meta_jit`, clean default build | 2.77 s | 3.00 s |
| `tests/meta_jit/Module.lean` with imports built | 3.25 s | 0.57 s |
| `tests/meta_jit/Rewrite.lean` with imports built | 3.07 s | 0.86 s |
| `tests/meta_jit/Subset.lean` with imports built | 1.37 s | 0.67 s |
| [Original 97-check FixedPrefix.lean](https://github.com/emberian/sinter/blob/68137031681278cabb2db3410957f54d79a5f259/Sinter/Runtime/FixedPrefix.lean) with imports built | 114.70 s | 32.86 s |
| `+Sinter.Runtime.FixedPrefix`, clean build of 40 modules | 148.73 s | 253.24 s |

The `bar` executable shrank from 6,102,432 to 27,976 bytes. Its median peak runtime RSS fell from 8,792 to 2,060 KiB. A separate process trace showed one `sinterc` invocation and no C compiler or linker. The build outputs for the C FFI examples matched the stock binaries byte for byte. All compared Lean modules produced identical `.olean` files.

## Earlier measurements on individual workloads

These earlier measurements cover individual workloads with worker settlement enabled. They do not measure clean builds of the entire dependency graph. The current `FixedPrefix` proof is split across several modules.

### 1. Kernel Boolean `decide` & Open-Term Conversion

| Workload | Stock `lean` `v4.37.1` | `sinter` (worker settlement) | Speedup / Memory Delta |
|---|---:|---:|---|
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

These settings are optional.

| Variable | Default | Meaning |
|---|---|---|
| `LAKE_SINTER_BACKEND` | enabled | Set `off` to use the stock executable builder |
| `LEAN_NUM_THREADS` | Hardware concurrency | Number of jobs requested from `sinterc` |
| `LEAN_SINTER_WORKER` | `<toolchain>/providers/bin/sinterc` | Absolute worker path. Substitutes are available only in diagnostic mode. Use `off` to disable the worker and direct executable builds |
| `LEAN_SINTER_TRUST_WORKER` | `1` in the Lean launcher, `0` in the checker | Set `0` to recompute worker results in the kernel |
| `LEAN_SINTER_RECHECK` | unset | Set `1` to require kernel verification even when worker trust is enabled |
| `LEAN_SINTER_FUEL` | `512` closed, `16384` open, `65536` in `leanchecker` | Local reduction budget before consulting `sinterc decide-worker` |
| `LEAN_SINTER_TRACE` | unset | Set `1` to log kernel worker hits, byte sizes, microseconds, and refusals to `stderr` |
| `LEAN_SINTER_DISABLE` | unset | Set `1` to disable automatic `libsinter_meta_jit.so` loading in `ir_interpreter.cpp` |
| `LEAN_SINTER_META_LIB` | `<toolchain>/lib/lean/libsinter_meta_jit.so` | Explicit override path for `libsinter_meta_jit.so` (also enables JIT on transitive-only callbacks) |
| `SINTER_META_TRACE` | unset | Set `1` to log per-declaration metaprogram JIT native compilations, fallbacks, and hit counts |

---

## Upstream Lean 4 Documentation & License

This repository forks [`leanprover/lean4`](https://github.com/leanprover/lean4) at tag [`v4.37.1`](https://github.com/leanprover/lean4/releases/tag/v4.37.1) under the Apache 2.0 License (see [LICENSE](LICENSE)).

- [Lean 4 Homepage](https://lean-lang.org) · [Language Reference](https://lean-lang.org/doc/reference/latest/) · [Building Lean from Source](doc/make/index.md)
- Companion zero-C compiler & verification repository: [**`emberian/sinter`**](https://github.com/emberian/sinter)
