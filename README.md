# Lean 4.37.1 with Sinter

This fork integrates [Sinter](https://github.com/emberian/sinter) with Lean, Lake and `leanchecker` on Linux x86-64. Use `lake +sinter build` to try direct native builds, `lean +sinter` for elaboration and `lake +sinter env leanchecker --fresh` to check an import closure in parallel.

On ten measured closures, [fresh replay](#parallel-fresh-replay) ran **about 9.5× faster** by geometric mean. [Native builds](#native-builds-and-the-community-zoo) and [metaprograms](#metaprogram-jit) had mixed results. The figures below identify their benchmark reports by IP number. Each report measured a specific snapshot on shared Linux hosts.

> **The bundled `providers/bin/sinterc` is trusted.** Both `lean` and `leanchecker` use successful worker conversion answers directly. This puts the worker, its code generator and the generated code in the kernel’s trusted base. Fresh replay with this fork shares that trust boundary.

## Install on Linux x86-64

Install `leanprover/lean4:v4.37.1` with elan and keep it installed. The new toolchain shares its headers, libraries and standard library modules. From a [Sinter checkout](https://github.com/emberian/sinter), point `LEAN_SRC` at a checkout of [the matching fork branch](https://github.com/emberian/lean4-sinter/tree/lean4-sinter-v4.37.1). Adjust the libc++ include path and choose a new destination directory.

```sh
LEAN_SRC=/path/to/lean4-sinter \
LIBCXX_HEADERS=/usr/lib/llvm-19/include/c++/v1 \
  bash host/build-lean4-sinter.sh "$HOME/.toolchains/sinter"
elan toolchain link sinter "$HOME/.toolchains/sinter"
```

The installer needs Clang, libc++ headers, a C compiler and GNU binutils. It reuses a complete set of provider artifacts from `.lake/build` or builds them in a temporary directory. For the latter it uses `curl` and `sha256sum` to fetch and verify sources from [Trjitt](https://github.com/emberian/trjitt/tree/d4705351543bee11a0c889a69591e6e75f63a284). For an offline install, set `SINTER_TRJITT_SRC` to a checkout of that revision.

In a compatible project, select the toolchain per command. The project’s `lean-toolchain` and Lake configuration can stay unchanged.

```sh
lake +sinter build
lean +sinter MyProof.lean
lake +sinter env leanchecker --fresh MyProject.Root
```

### Check a result independently

The [kernel](src/kernel/sinter_bool.h) validates the executable-relative path of `providers/bin/sinterc`. It checks the socket peer’s credentials and executable identity for a shared worker. If the daemon is unavailable or fails authentication, the kernel can start a private worker. An unbundled worker, refusal or malformed answer leaves the conversion to Lean (IP54, IP63). These identity checks do not verify the mathematics of a successful answer.

To disable worker reduction while retaining the fork, use the first command. For an independent kernel check of the same built closure, use the second command with the stock release. Replace `MyProject.Root` with your module name.

```sh
LEAN_SINTER_WORKER=off lake +sinter env leanchecker --fresh MyProject.Root
lake +leanprover/lean4:v4.37.1 env leanchecker --fresh MyProject.Root
```

## What Lake builds

- [Executables](src/lake/Lake/Build/Executable.lean) compile with the bundled `sinterc`. Lake links cached `.sinter.o` module objects when a project has some, otherwise it compiles the whole program, and it falls back to `leanc` when `sinterc` declines. Run `lake +sinter -v build` to see the route. Set `LAKE_SINTER_PLANNER=on` to first try a checked source replacement of `main`. The planner skips projects with initializers or mismatched inputs.
- When planning declines, Lake can compile separate objects or pass the imported and root `.olean` files to `sinterc compile-olean`. Eligible self-contained programs become static ELF executables in `.lake/build/bin` without compiling module C or running a system linker. A toolchain catalog and archive can reuse native code, with checks after relocation (IP66, IP75).
- [Foreign calls](https://github.com/emberian/sinter/blob/main/tests/run_foreign_abi.sh) use fixed SysV prototypes. Lake forwards supported `-L` and `-l` options and shared objects. Reachable C imports require a dynamic loader and libc. Local library paths must remain valid. The callee and its declared prototype are trusted. Borrowed strings and byte arrays must stay read-only and cannot be retained (IP84).
- [Module plugins](src/lake/Lake/Build/Module.lean) can use `sinterc compile-ir --plugin` and the companion `sinter-ir-plugin`. A supported `Module:dynlib` uses Lean IR, generated C declarations for ABI checks, a prebuilt helper and `ld.lld`. The build skips per-module C compilation. Other eligible modules defer C emission until needed (IP61, IP65, IP74).
- [Compiler processes](src/lake/Lake/Build/Run.lean) can fork from a single-threaded Linux server. Matching import headers can share checkpoints. Children revalidate inputs before elaboration. A private `AF_UNIX` socket lets jobs share a decision daemon with separate client sessions (IP63, IP70).

Targets requiring interpreter support, extra object files, static archives or unsupported foreign signatures can fall back to `leanc`. Use `lake +sinter -v build` for details. Use `LAKE_SINTER_BACKEND=off` to select the standard builders independently of kernel reduction.

## Parallel fresh replay

[Lean’s replay driver](src/Lean/Replay.lean) starts with an empty environment. The [C++ scheduler](src/kernel/environment.cpp) builds the dependency graph and checks ready declarations against immutable snapshots of already checked declarations. It verifies generated constructors and recursors and retries serially on failure to recover the original diagnostics. [Rejection tests](tests/pkg/leanchecker/ForgeReplay.lean) cover cycles, malformed bodies and bad generated declarations (IP55, IP64).

[IP64’s integrated release](https://github.com/emberian/lean4-sinter/commit/40254ba) used default settings on an eight-CPU allocation. Each pair ran `leanchecker -v --fresh` from launch to exit on matching inputs, once per root, against stock Lean v4.37.1. The **9.47× geometric mean** weights each closure equally. The **9.73× ratio of summed wall times** gives longer runs more weight.

| Import root | Stock | Fork | Stock / fork |
|---|---:|---:|---:|
| `Sinter.Runtime.FixedPrefix` | 177.94 s | 12.62 s | 14.10× |
| `Sinter.Runtime.Prefix.BigNat` | 121.31 s | 11.46 s | 10.59× |
| `Sinter.Runtime.Prefix.Allocator` | 102.25 s | 10.62 s | 9.63× |
| `Seymour.Basic.Basic` | 378.11 s | 38.47 s | 9.83× |
| `Series.Misc.ENat` | 194.14 s | 20.76 s | 9.35× |
| `Mathlib.NumberTheory.FactorisationProperties` | 99.78 s | 11.76 s | 8.49× |
| `Mathlib.Combinatorics.Enumerative.Stirling` | 87.64 s | 10.69 s | 8.20× |
| `Std.Tactic.BVDecide` | 58.65 s | 7.58 s | 7.73× |
| `ForbiddenMatrix.Containment` | 90.42 s | 9.97 s | 9.07× |
| `equational_theories.MemoFinOp` | 90.81 s | 10.07 s | 9.01× |
| **Sum of ten runs** | **1,401.04 s** | **144.00 s** | **9.73×** |

The comparison covers the whole fork, including [kernel inference and conversion](src/kernel/type_checker.cpp). IP54 measured a 1.374× geometric mean across eight roots with one Lean thread on an earlier build. IP64’s separate isolated build with eight threads measured 9.17× by summed time. Peak memory can rise. For `Seymour.Basic.Basic` in the integrated run, peak RSS rose from 4,084,784 to 4,586,556 KiB. A full replay loads the closure and can exceed the memory needed to compile a single module.

## Elaboration and kernel decisions

### Metavariable-neutral conversion

[`Lean.Meta.whnf`](src/Lean/Meta/WHNF.lean) and [`Lean.Meta.isDefEq`](src/Lean/Meta/ExprDefEq.lean) can probe the worker after ordinary checks. For eligible queries, identical applications of an unassigned metavariable share a rigid local on both sides. Distinct applications remain distinct. The worker never assigns a metavariable. A positive witness can close the comparison. A negative or inconclusive reply returns control to Lean, which can still make an assignment. Transparency and local-context guards remain in force.

[IP72](https://github.com/emberian/lean4-sinter/commit/4668736) compared the new path with the earlier fork, which already had the IP62 Meta hooks. Medians cover five alternating pairs, one Lean thread and a disabled metaprogram JIT. Inner time covers the measured operations. Process time also includes startup, elaboration, kernel checking and serialization.

| Fixture | Inner time before → after | Inner speedup | Process before → after | Process speedup |
|---|---:|---:|---:|---:|
| Dependent equality with an unassigned function | 1,818.52 → 85.51 ms | **21.27×** | 2.207 → 0.482 s | **4.58×** |
| `simp` with a custom discharger | 768.11 → 83.56 ms | 9.19× | 2.439 → 1.584 s | 1.54× |
| Constructor at an unknown index | 125.52 → 88.85 ms | 1.41× | 0.645 → 0.574 s | 1.12× |

These fixtures check that unknowns remain unassigned until needed. The [regression suite](tests/elab/metaSinter.lean) also exercises declines and required assignments. These results are specific to the measured probes.

### Demand JIT for decisions

The [decision worker](https://github.com/emberian/sinter/commit/eac4716) lowers a typed Boolean entry first. A call to an uncompiled slot requests that body and can discover more callees. A compatible new root can reuse compiled procedures. The worker evaluates the new query afresh.

In IP71 the Allocator capture started with six slots for 1,645 declarations in **0.674 ms**. This measured planning alone, excluding quotation, decoding, purity checks, process launch and evaluation. In the Shape capture, the first run reached 54 procedures and a new root compiled one more in 411 µs. On a separate synthetic file the complete process took **1.93 s versus 1.48 s stock**. The three Prefix files used the graph evaluator for all 160 queries. A native worker reply can include graph evaluation and compiled residual branches (IP57, IP71).

### Metaprogram JIT

The [interpreter](src/library/ir_interpreter.cpp) separately counts hot calls from tactics, macros, elaborators and `simproc`s. It loads `libsinter_meta_jit.so` on demand and can reuse relocatable code across processes. Unsupported functions can stay interpreted. IP56 recorded zero provider loads on two cold controls, with small timing differences. **Use a trusted local cache directory.** The cache holds executable input and its checksum only detects corruption (IP61).

- In [IP67](https://github.com/emberian/sinter/commit/629930c), fresh processes using an explicit provider and warm caches ran `Module.lean` **6.16×** and `Rewrite.lean` **4.20×** faster than stock. All five tested Mathlib files were slower than stock with automatic discovery. Their medians summed to **7.191 s stock versus 8.306 s on the fork**. The kernel worker was off.
- The [Lean IR lifter](https://github.com/emberian/sinter/blob/main/Sinter/Frontend/LeanIrToAnf.lean) sends eligible explicit-RC functions directly through SSA, preserving effect order. In IP88, median process times **rose 25.1% for Module, 23.4% for Rewrite and 7.0% for Tally** against the previous provider. Warm execution also slowed. Heap access and small-Nat helpers still require calls. The output `.olean` files matched stock. The proof covers the functional scalar and control-flow fragment, excluding heap and host calls.

## Native builds and the Community Zoo

**Cold con-leche compilation took about 19 s** in [IP75’s earlier run](https://github.com/emberian/sinter/commit/3c6cbc8). This started from 2,670 compiled inputs in a fresh process without a project cache. The filesystem cache was left in place. The recorded `leanc -O3` build from generated C took 175.34 s.

| `olean-compare` build, including native replay | Wall time |
|---|---:|
| Earlier compiler, without catalog / with installed archive | 18.86 / 19.66 s |
| [Later compiler with debug information](https://github.com/emberian/sinter/commit/1c92d39), without catalog / with installed archive | 25.98 / 23.66 s |
| Clean `lake +sinter build` from source, earlier compiler with updated fuel budget | 112.29 s |

The later installed build was **7.41×** faster than the recorded C build. Both direct paths passed 43/43 CLI checks on each revision. The later build includes several other changes, so the timing difference cannot isolate debug information costs.

**Community Zoo.** [IP59](https://github.com/emberian/sinter/commit/eb85a40) matched 46/46 checksums using [selected workloads and drivers](https://github.com/emberian/sinter/blob/main/tests/community_zoo.py). The table reports medians of per-project ratios against `leanc -O3 -DNDEBUG`. The serial execution measurements include process startup.

| Metric | Sinter / Lean | Lower with Sinter |
|---|---:|---:|
| Process CPU | 0.972× | 24/46 |
| Wall time | 0.985× | 23/46 |
| Peak RSS (`VmHWM`) | 0.235× | 46/46 |
| Source through link | 0.591× | 45/46 |

Rotating the same binaries yielded 0.963× CPU and 25/46 wins. `lean4-parseit` used 3.659× stock CPU in the serial run. In IP75’s sample of eleven Zoo executables the direct compiler achieved a 2.230× geometric mean speedup. The corresponding clean Lake builds were slightly slower than stock (**0.978×** speedup).

**Clean packages.** In IP70, Tandem improved from 10.568 to 5.053 s, while KernelKey including `tie` slowed from 22.179 to 27.417 s. Sampled peak proportional memory across the process tree rose on four of five workloads. All 116 module artifacts matched stock per pass. The whole-toolchain comparison includes changes beyond import sharing. Tandem was also faster than stock with checkpoints disabled.

### Other compiler and runtime features

These are [Sinter compiler and runtime facilities](https://github.com/emberian/sinter#compiler-and-runtime). Some require a direct CLI invocation or a native emitter client.

| Facility | Scope and limits |
|---|---|
| Separate compilation (IP82) | `sinterc compile-mod` writes objects and `.sinter.rmeta` interfaces. `link-mods` replays reachable code for Linux x86-64. With `--thinlto`, consumers must rebuild if a pinned unfolding changes. Resident rebuilds won on the eight-module fixture. Fresh-process rebuilds lost to whole-program compilation on both fixtures. |
| Autovectorization (IP83) | Independent scalar pairs and counted maps can use SIMD. The flat-add loop sped up about 1.89× on x86-64 (about 1.81× on repeat). Across 42 programs wall time was essentially flat. **`mandelbrot` slowed by 21.6%** and the regression repeated on another CPU. The selector packs a multiply pair whose results immediately return to scalar registers. |
| DWARF and stack probes (IP86) | Freestanding Linux x86-64 executables include unwind tables and declaration ordinals, which can differ from source line numbers. Stack probes require an OS or runtime guard page to catch overflow. |
| Stacklets and epoll (IP87) | The native emitter offers one-shot resume tickets and a Linux reactor. A single test thread completed 10,000 pipe and timer waits. Callers manage roots and stack space. Lean’s synchronous I/O stays synchronous. |
| Incinerator (IP89, IP90) | Eligible local leaves can use traced storage. Highly shared immutable graphs can become traced, and local cycle GC can reclaim counted reference cycles. At 500,000 discarded `IO.Ref` cycles the test measured 2,120 KiB peak RSS versus 32,736 KiB stock. Concurrent collection requires scheduler cooperation and roots. |

## Configuration

| Variable | Effect |
|---|---|
| `LAKE_SINTER_BACKEND=off` | Use the standard executable and plugin builders. |
| `LAKE_SINTER_ZYGOTE=off` | Launch fresh compiler processes on Linux. |
| `LAKE_SINTER_CHECKPOINTS` | The default `auto` shares repeated import headers. `on` admits first uses and `off` keeps the server without checkpoints. |
| `LEAN_NUM_THREADS` | Control Lean parallelism. Fresh replay defaults to at most eight workers. Set `1` for serial replay. |
| `LEAN_SINTER_WORKER=off` | Disable worker reduction and Lake’s direct Sinter builds. Only the bundled provider can settle kernel conversions. |
| `LEAN_SINTER_SOCKET` | Lake normally manages the socket. Set the variable to an empty string for per-process workers. |
| `LEAN_SINTER_META=off` | Disable elaborator conversion probes while keeping kernel worker reduction. |
| `LEAN_SINTER_FUEL` | Override local reduction budgets before a worker probe. The Lake compiler server and installed `leanchecker` use a higher default than standalone `lean`. |
| `LEAN_SINTER_TRACE=1` | Log worker requests, timings and refusals. |
| `LEAN_SINTER_DISABLE=1` | Disable the interpreter’s metaprogram JIT independently of the decision worker. |
| `LEAN_SINTER_META_LIB` | Override the automatically discovered `libsinter_meta_jit.so` with a trusted provider. An explicit path changes the loading policy. |
| `LEAN_SINTER_CACHE_DIR` | Select a private executable cache or set `off` to disable disk caching. The default tries `.lake/build/sinter-meta` and then the user cache. |
| `SINTER_META_TRACE=1` and `SINTER_META_CACHE_TRACE=1` | Trace interpreter dispatch and provider cache activity, respectively. |

## Upstream documentation and license

This repository forks [Lean v4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) under the [Apache 2.0 License](LICENSE).

[Lean homepage](https://lean-lang.org) · [Language reference](https://lean-lang.org/doc/reference/latest/) · [Building Lean](doc/make/index.md) · [Sinter compiler](https://github.com/emberian/sinter)
