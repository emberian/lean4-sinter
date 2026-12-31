# Lean 4.37.1 with Sinter (`lake +sinter`)

Drop-in high-performance Lean 4.37.1 toolchain powered by [**Sinter**](https://github.com/emberian/sinter):
- **`7.10×–13.78×` faster (`9.50×` total speedup)** fresh import-closure kernel verification (`lake +sinter env leanchecker --fresh`) across Mathlib, LeanSAT, Seymour, Series, and Sinter closures (plus **`1.37×` faster single-thread** kernel checking via $O(N)$ spine-batched `infer_app` & flat checker caches),
- **`8.74×–9.58×` faster cold verified executable builds** on large applications (`con-leche` 2,670 imports: `18.30–20.06 s` vs. `175.34 s` `leanc -O3`), **`174×` smaller static binaries** (`0 DT_NEEDED`), **`4.29×` lower median runtime RAM (`46 / 46` community projects)**, and **`< 1.0×` median runtime CPU (`0.963×–0.972×`, beating `leanc -O3` on `25 / 46` unmodified repos)**,
- **Elaborator-side `Lean.Meta.{whnf,isDefEq}` & kernel conversion acceleration** (`22.41×` inner / `3.49×` whole-process dependent `Meta.isDefEq`, `9.81×–12.49×` on 97-goal `FixedPrefix`, `24.8×–28.5×` on `Paged`/`IndexSweep`),
- **Zero-cold-tax native metaprogram, tactic, macro & `simproc` JIT** (`libsinter_meta_jit.so`, `0` `dlopen`s on cold files, persistent `.lake/build/sinter-meta` disk cache, inline Lean RC/tag fast-paths, and zero-`clang` `Module:dynlib` `.so` plugin generation),
- **Single-threaded Linux copy-on-write `fork()` Lake build server**, deferred `.c` emission, and one build-scoped `AF_UNIX` `sinterc decide-daemon` shared across all parallel `lean` jobs.

No project configuration, `lakefile` edits, or environment variables are required after installation.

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

## How `lake +sinter build` Works

- **Direct zero-C static executables ([Executable.lean](src/lake/Lake/Build/Executable.lean)):** For eligible `lean_exe` targets, Lake passes the transitive workspace `.olean`s and root `.olean` directly to `sinterc compile-olean` (using the pre-indexed toolchain catalog and checked stdlib templates), producing a freestanding static ELF in `.lake/build/bin` with **zero C compilation and zero system linker calls**.
- **Direct IR `.so` module plugins ([Module.lean](src/lake/Lake/Build/Module.lean)) & deferred `.c` emission:** Lake defers `.c` emission during module elaboration until a native C facet actually requests it, and builds eligible `Module:dynlib` (`precompileModules = true` / `--load-dynlib`) shared objects directly from Lean IR via `sinterc compile-ir --plugin` without invoking `clang`.
- **Linux COW `fork()` build server & shared `AF_UNIX` decision daemon ([Run.lean](src/lake/Lake/Build/Run.lean), [shell.cpp](src/util/shell.cpp)):** Across multi-module builds, Lake starts a single-threaded pre-`task_manager` Lean server that `fork()`s module compilation jobs with copy-on-write shared initialization and shares one authenticated `sinterc decide-daemon` over a private `AF_UNIX` socket.
- **Automatic `leanc` fallback:** Targets with `supportInterpreter`, custom link objects/flags, or unsupported C FFI automatically fall back to the stock `leanc` build (`lake +sinter -v build` shows the reason).

## Kernel & Elaborator Acceleration, Parallel Replay, and Metaprogram JIT

**Kernel trust.** Both `lean` and `leanchecker` accept conversion answers from the bundled `providers/bin/sinterc` directly (verified by realpath and `SO_PEERCRED` executable identity relative to the running binary). The bundled worker and its code generator are part of the trusted base; unbundled paths, refusals, or malformed replies fall back to Lean reduction. Set `LEAN_SINTER_WORKER=off` for pure C++ kernel reduction without the worker, or replay outputs with stock `leanprover/lean4:v4.37.1` `leanchecker --fresh` as an external verifier.

- **Single-thread C++ kernel & elaborator (`type_checker.cpp`, `Lean.Meta.{WHNF,ExprDefEq}`):** Checked application inference (`infer_app`) batches full argument spines in $O(N)$ (`21.89×` faster on 256-arg dependent telescopes), checker tables use inline-hash linear probing with `is_prop` memoization (`-24.5%` 1-thread replay CPU across all roots), and `Lean.Meta.{whnf,isDefEq}` routes expensive metavar-free `.default`/`.all` reductions to `sinter::reduce` during elaboration while preserving `.reducible`/`.instances` transparency.
- **Parallel topological `leanchecker --fresh` (`environment.cpp`, `Replay.lean`):** Fresh replay extracts dependency graphs in parallel C++ and verifies proof and opaque bodies concurrently across worker threads against each declaration's exact immutable predecessor environment, scaling across 8 striped `sinterc` sessions.
- **Metaprograms, custom tactics, macros & `simproc`s (`ir_interpreter.cpp`, `libsinter_meta_jit.so`):** Counts calls in C++ (`0` `dlopen`s on cold files), shares compiled native entries across `evalConst` / `with_interpreter` calls, supports `0..16`-parameter functions, initialized `_closed_*` globals, string literals, mixed scalar constructors, Perceus `.reset`/`.reuse`, inline x86-64 `m_tag`/`m_rc` fast-paths, and persists relocatable native blobs in `.lake/build/sinter-meta`.

---

## Measured Benchmarks on Linux x86-64

### 1. Parallel Fresh Kernel Certification (`lake +sinter env leanchecker --fresh`, 8 CPUs)

Paired full-closure `leanchecker -v --fresh <Root>` runs against stock Lean `v4.37.1` (`6be762c`), verifying identical `.olean` SHA-256 digests from an empty kernel environment:

| Root Closure (~100K–250K Transitive Decls) | Stock `v4.37.1` | `sinter` (8 CPUs) | Speedup |
|---|---:|---:|---:|
| **`Sinter.Runtime.FixedPrefix`** | `174.51 s` | **`12.66 s`** | **`13.78×`** |
| **`Sinter.Runtime.Prefix.BigNat`** | `119.86 s` | **`11.01 s`** | **`10.88×`** |
| **`Series.Misc.ENat`** | `186.41 s` | **`19.47 s`** | **`9.57×`** |
| **`Sinter.Runtime.Prefix.Allocator`** | `101.48 s` | **`10.81 s`** | **`9.38×`** |
| **`Seymour.Basic.Basic`** | `359.16 s` | **`38.57 s`** | **`9.31×`** |
| **`ForbiddenMatrix.Containment`** | `85.29 s` | **`9.80 s`** | **`8.70×`** |
| **`Mathlib.NumberTheory.FactorisationProperties`** | `96.74 s` | **`11.21 s`** | **`8.63×`** |
| **`Mathlib.Combinatorics.Enumerative.Stirling`** | `87.41 s` | **`10.47 s`** | **`8.35×`** |
| **`equational_theories.MemoFinOp`** | `81.53 s` | **`10.27 s`** | **`7.94×`** |
| **`Std.Tactic.BVDecide`** | `51.54 s` | **`7.26 s`** | **`7.10×`** |
| **Total Across All 10 Closures** | **`1,343.93 s`** | **`141.53 s`** | **`9.50×` (`9.24×` geomean)** |

Pinned to **1 thread** (`LEAN_NUM_THREADS=1`), `lean4-sinter` still beats stock across **8 / 8** measured closures (`1.374×` geomean; `BigNat` `182.2 → 84.0 s` = `2.17×` faster at `2.91 → 1.47 GB` RSS; `Allocator` `157.0 → 81.2 s` = `1.93×` faster at `2.49 → 1.46 GB` RSS).

### 2. Native Executable Compilation & 46-Repo Community Lean 4 Zoo (`lake +sinter build`)

| Benchmark / Suite | Stock `v4.37.1` (`leanc -O3`) | `sinter` | Advantage |
|---|---:|---:|---|
| **`con-leche`** (`2,670` imports, cold verified build) | `175.34 s` · `161.9 MB` ELF | **`18.30–20.06 s` · `10.55 MB` static ELF** | **`8.74×–9.58×` faster compile**, `15.3×` smaller, `0 DT_NEEDED` |
| **46-Repo Community Zoo — Runtime RAM (`VmHWM`)** | `~9.0–69.8 MB` | **`~2.08 MB` (`50.7 KB` summed live heap across all 46!)** | **Wins `46 / 46` repos (`4.29×` less RAM median)** |
| **46-Repo Community Zoo — Runtime CPU** | `1.000×` baseline | **`0.963×–0.972×` median** (`seLe4n` `5.68×`, `percolator` `5.75×`, `LeanSerde` `3.79×`, `beamc` `2.65×`, `lean-regex` `2.66×`) | **Faster median CPU than `leanc -O3` (`25 / 46` wins)** |
| **46-Repo Community Zoo — Compile + Link & Size** | `1.000×` | **`0.574×` full build (`2.95×` faster backend+link)** · **`174×` smaller ELF** | **Wins `45 / 46` build speed, `46 / 46` binary size** |
| **Lake `examples/deps/bar`** (unmodified 8-module pkg) | `1.66 s` · `6.10 MB` · `8.48 MB` RSS | **`1.45 s` (`0.41 s` warm) · `26.7 KB` · `2.06 MB` RSS** | `0` `clang`/`ld` calls, `228×` smaller binary, `4.12×` less RAM |

### 3. Elaboration, Kernel `decide`, Open Conversion & Tactic JIT

| Workload | Stock `v4.37.1` | `sinter` | Speedup & Artifact Check |
|---|---:|---:|---|
| **`IndexSweep.lean` / `Paged.lean`** (closed reflection) | — | All kernel hits | **`28.46×` / `24.78×` faster, `7.5×–7.8×` lower RSS** |
| **Dependent `Lean.Meta.isDefEq`** (elaborator hook) | `1,458.8 ms` (`1,074.2 ms` inner) | **`418.2 ms` (`47.9 ms` inner)** | **`3.49×` process (`22.41×` inner)**, byte-identical `.olean` |
| **Original 97-goal `FixedPrefix.lean`** (imports built) | `92.77 s` (`1.80 GB` RSS) | **`7.43–9.46 s` (`0.69 GB` RSS)** | **`9.81×–12.49×` faster, `2.59×` lower RSS**, identical `.olean` |
| **`Prefix.Allocator` / `Prefix.BigNatChecks`** (imports built) | `53.94 s` / `63.77 s` | **`9.20 s` / `10.47 s`** | **`5.86×` / `6.09×` faster**, identical `.olean` |
| **DeepMind `formal-conjectures` `Erdos1141Prop 1722`** | OOM (`> 2.66 GB` RSS) | **`2.62–3.57 s` / `1.54 GB` RSS** | Completes with standard `{propext, Classical.choice, Quot.sound}` |
| **`OpenTable.lean` / `OpenPositive.lean`** (open `fvar` NbE) | `1.662 s` / `1.775 s` | **`0.501 s` / `0.611 s`** | **`3.32×` / `2.91×` faster**, identical `.olean` |
| **`tests/meta_jit` clean 7-module package build** | `4.029 s` | **`1.489 s`** (`198,380` native JIT entries) | **`2.71×` faster clean package build**, identical `.olean`s |
| **`Module.lean` / `Rewrite.lean` / `Subset.lean`** (tactic JIT) | `2.23 s` / `1.94 s` / `0.91 s` | **`0.40 s` / `0.57 s` / `0.52 s`** | **`5.58×` / `3.40×` / `1.75×` faster**, `0` RC leaks |
| **`MathlibTest.Tactic.Ring.Ring`** (transitive Mathlib tactic) | `3.382 s` | **`1.986 s`** | **`1.70×` faster (`5 / 5` wins)**, identical `.olean` |
| **Cold Mathlib controls (`Bool.Basic`, `MatrixOperations`)** | `0.677 s` / `0.742 s` | **`0.666 s` / `0.783 s`** | **`0` `dlopen`s** (zero startup tax on cold files) |

---

## Configuration & Environment Variables

These settings are optional.

| Variable | Default | Meaning |
|---|---|---|
| `LAKE_SINTER_BACKEND` | enabled | Set `off` to use the stock executable and plugin builders |
| `LAKE_SINTER_ZYGOTE` | enabled on Linux | Set `off` to spawn fresh `lean` processes instead of forking from the Lake build server |
| `LEAN_NUM_THREADS` | Hardware concurrency | Number of parallel threads for `lean`, `leanchecker`, and `sinterc` |
| `LEAN_SINTER_WORKER` | `<toolchain>/providers/bin/sinterc` | Only the bundled provider can settle conversions. Use `off` to disable the worker and direct builds |
| `LEAN_SINTER_SOCKET` | Managed by Lake | Authenticated `AF_UNIX` path for the build-scoped `sinterc decide-daemon` (set empty to force per-process workers) |
| `LEAN_SINTER_META` | enabled | Set `off` to disable elaborator-side `Lean.Meta.{whnf,isDefEq}` worker probes while keeping kernel acceleration |
| `LEAN_SINTER_FUEL` | `512` closed, `16384` open, `65536` in `leanchecker` | Local reduction budget before consulting `sinterc` |
| `LEAN_SINTER_TRACE` | unset | Set `1` to log worker hits, byte sizes, microseconds, and refusals to `stderr` |
| `LEAN_SINTER_CACHE_DIR` | `.lake/build/sinter-meta` / `$XDG_CACHE_HOME/sinter-meta` | Persistent on-disk native cache directory for `libsinter_meta_jit.so` (`off` disables disk caching) |
| `LEAN_SINTER_DISABLE` | unset | Set `1` to disable automatic `libsinter_meta_jit.so` loading in `ir_interpreter.cpp` |
| `LEAN_SINTER_META_LIB` | `<toolchain>/lib/lean/libsinter_meta_jit.so` | Explicit override path for `libsinter_meta_jit.so` |
| `SINTER_META_TRACE` | unset | Set `1` to log per-declaration metaprogram JIT native compilations, fallbacks, and hit counts |

---

## Upstream Lean 4 Documentation & License

This repository forks [`leanprover/lean4`](https://github.com/leanprover/lean4) at tag [`v4.37.1`](https://github.com/leanprover/lean4/releases/tag/v4.37.1) under the Apache 2.0 License (see [LICENSE](LICENSE)).

- [Lean 4 Homepage](https://lean-lang.org) · [Language Reference](https://lean-lang.org/doc/reference/latest/) · [Building Lean from Source](doc/make/index.md)
- Companion zero-C compiler & verification repository: [**`emberian/sinter`**](https://github.com/emberian/sinter)
