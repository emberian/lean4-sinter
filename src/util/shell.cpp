/*
Copyright (c) 2013 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Leonardo de Moura
*/
#if defined(LEAN_SINTER_ZYGOTE) || defined(LEAN_SINTER_CLIENT)
#include <cerrno>
#include <cstdint>
#include <cstring>
#include <fcntl.h>
#include <sys/socket.h>
#include <sys/un.h>
#include <unistd.h>
#include <vector>

namespace {
constexpr size_t max_request = 128 * 1024;

bool same_user(int fd) {
    ucred cred{};
    socklen_t size = sizeof(cred);
    return getsockopt(fd, SOL_SOCKET, SO_PEERCRED, &cred, &size) == 0 &&
        size == sizeof(cred) && cred.uid == geteuid();
}

int local_socket(char const * path, bool server) {
    sockaddr_un addr{};
    if (!*path || strlen(path) >= sizeof(addr.sun_path)) return -1;
    addr.sun_family = AF_UNIX;
    strcpy(addr.sun_path, path);
    int fd = socket(AF_UNIX, SOCK_SEQPACKET | SOCK_CLOEXEC, 0);
    if (fd < 0) return -1;
    auto sa = reinterpret_cast<sockaddr *>(&addr);
    if (server ? bind(fd, sa, sizeof(addr)) == 0 :
        connect(fd, sa, sizeof(addr)) == 0 && same_user(fd)) return fd;
    close(fd);
    return -1;
}
}
#endif

#ifdef LEAN_SINTER_CLIENT
// argv[1] is a build-private socket, argv[2] is the ordinary compiler launcher.
// A packet is either accepted in full or not sent. Never retry a dispatched job.
int main(int argc, char ** argv) {
    if (argc < 3) return 2;
    auto fallback = [&]() {
        execv(argv[2], argv + 2);
        return 127;
    };
    int fd = local_socket(argv[1], false);
    if (fd < 0) return fallback();
    int cwd = open(".", O_PATH | O_DIRECTORY | O_CLOEXEC);
    if (cwd < 0) return fallback();
    std::vector<char> data(sizeof(uint32_t));
    uint32_t n = argc - 2;
    memcpy(data.data(), &n, sizeof(n));
    for (auto list : {argv + 2, environ}) {
        for (; *list; ++list) {
            size_t len = strlen(*list) + 1;
            if (len > max_request - data.size()) return fallback();
            data.insert(data.end(), *list, *list + len);
        }
    }
    int fds[] = {cwd, STDIN_FILENO, STDOUT_FILENO, STDERR_FILENO};
    alignas(cmsghdr) char control[CMSG_SPACE(sizeof(fds))]{};
    iovec io{data.data(), data.size()};
    msghdr msg{};
    msg.msg_iov = &io;
    msg.msg_iovlen = 1;
    msg.msg_control = control;
    msg.msg_controllen = sizeof(control);
    auto c = CMSG_FIRSTHDR(&msg);
    c->cmsg_level = SOL_SOCKET;
    c->cmsg_type = SCM_RIGHTS;
    c->cmsg_len = CMSG_LEN(sizeof(fds));
    memcpy(CMSG_DATA(c), fds, sizeof(fds));
    if (sendmsg(fd, &msg, MSG_NOSIGNAL) < 0) return fallback();
    close(cwd);
    uint8_t status;
    ssize_t bytes;
    do { bytes = recv(fd, &status, 1, 0); } while (bytes < 0 && errno == EINTR);
    return bytes == 1 ? status : 125;
}
#else
#include <iostream>
#include <mutex>
#include <fstream>
#include <signal.h>
#include <cctype>
#include <cstdlib>
#include <string>
#include <utility>
#include <vector>
#include <set>
#include "runtime/stackinfo.h"
#include "runtime/interrupt.h"
#include "runtime/memory.h"
#include "runtime/thread.h"
#include "runtime/debug.h"
#include "runtime/sstream.h"
#include "runtime/array_ref.h"
#include "runtime/object_ref.h"
#include "runtime/option_ref.h"
#include "runtime/utf8.h"
#include "util/macros.h"
#include "util/io.h"
#include "util/options.h"
#include "util/option_declarations.h"
#include "library/elab_environment.h"
#include "kernel/kernel_exception.h"
#include "kernel/trace.h"
#include "library/dynlib.h"
#include "library/formatter.h"
#include "library/module.h"
#include "library/time_task.h"
#include "library/util.h"
#include "library/print.h"
#include "initialize/init.h"
#include "library/ir_interpreter.h"
#ifdef _MSC_VER
#include <io.h>
#define STDOUT_FILENO 1
#else
#include <getopt.h>
#include <unistd.h>
#endif
#if defined(LEAN_EMSCRIPTEN)
#include <emscripten.h>
#endif
#include "githash.h" // NOLINT

#ifdef LEAN_WINDOWS
#include <windows.h>
#endif

#ifdef _MSC_VER
// extremely simple implementation of getopt.h
enum arg_opt { no_argument, required_argument, optional_argument };

struct option {
    const char name[20];
    arg_opt has_arg;
    int *flag;
    char val;
};

static char *optarg;
static int optind = 1;

int getopt_long(int argc, char *in_argv[], const char *optstring, const option *opts, int *index) {
    optarg = nullptr;
    if (optind >= argc)
        return -1;

    char *argv = in_argv[optind];
    if (argv[0] != '-') {
        // find first -opt if any
        int i = optind;
        bool found = false;
        for (; i < argc; ++i) {
            if (in_argv[i][0] == '-') {
                found = true;
                break;
            }
        }
        if (!found)
            return -1;
        auto next = in_argv[i];
        // FIXME: this doesn't account for long options with arguments like --foo arg
        memmove(&in_argv[optind + 1], &in_argv[optind], (i - optind) * sizeof(argv));
        argv = in_argv[optind] = next;
    }
    ++optind;

    // long option
    if (argv[1] == '-') {
        auto eq = strchr(argv, '=');
        size_t sz = (eq ? (eq - argv) : strlen(argv)) - 2;
        for (auto I = opts; *I->name; ++I) {
            if (!strncmp(I->name, argv + 2, sz) && I->name[sz] == '\0') {
                assert(!I->flag);
                switch (I->has_arg) {
                case no_argument:
                    if (eq) {
                        std::cerr << in_argv[0] << ": option doesn't take an argument -- " << I->name << std::endl;
                        return '?';
                    }
                    break;
                case required_argument:
                    if (eq) {
                        optarg = eq + 1;
                    } else {
                        if (optind >= argc) {
                            std::cerr << in_argv[0] << ": option requires an argument -- " << I->name << std::endl;
                            return '?';
                        }
                        optarg = in_argv[optind++];
                    }
                    break;
                case optional_argument:
                    if (eq) {
                        optarg = eq + 1;
                    }
                    break;
                }
                if (index)
                  *index = I - opts;
                return I->val;
            }
        }
        return '?';
    } else {
        auto opt = strchr(optstring, argv[1]);
        if (!opt)
            return '?';

        if (opt[1] == ':') {
            if (argv[2] == '\0') {
                if (optind < argc) {
                    optarg = in_argv[optind++];
                } else {
                    std::cerr << in_argv[0] << ": option requires an argument -- " << *opt << std::endl;
                    return '?';
                }
            } else {
                optarg = argv + 2;
            }
        }
        return *opt;
    }
}
#endif

using namespace lean; // NOLINT

static struct option g_long_options[] = {
    {"version",      no_argument,       0, 'v'},
    {"help",         no_argument,       0, 'h'},
    {"githash",      no_argument,       0, 'g'},
    {"short-version", no_argument,      0, 'V'},
    {"run",          no_argument,       0, 'r'},
    {"o",            optional_argument, 0, 'o'},
    {"i",            optional_argument, 0, 'i'},
    {"stdin",        no_argument,       0, 'I'},
    {"root",         required_argument, 0, 'R'},
    {"memory",       required_argument, 0, 'M'},
    {"trust",        required_argument, 0, 't'},
    {"profile",      no_argument,       0, 'P'},
    {"stats",        no_argument,       0, 'a'},
    {"quiet",        no_argument,       0, 'q'},
    {"deps",         no_argument,       0, 'd'},
    {"src-deps",     no_argument,       0, 'O'},
    {"deps-json",    no_argument,       0, 'N'},
    {"timeout",      optional_argument, 0, 'T'},
    {"c",            optional_argument, 0, 'c'},
    {"bc",           optional_argument, 0, 'b'},
    {"features",     no_argument,       0, 'f'},
    {"exitOnPanic",  no_argument,       0, 'e'},
#if defined(LEAN_MULTI_THREAD)
    {"threads",      required_argument, 0, 'j'},
    {"tstack",       required_argument, 0, 's'},
    {"server",       no_argument,       0, 'S'},
    {"worker",       no_argument,       0, 'W'},
#endif
    {"plugin",       required_argument, 0, 'p'},
    {"load-dynlib",  required_argument, 0, 'l'},
    {"setup",        required_argument, 0, 'u'},
    {"error",        required_argument, 0, 'E'},
    {"json",         no_argument,       0, 'J'},
    {"print-prefix", no_argument,       0, 'x'},
    {"print-libdir", no_argument,       0, 'L'},
    {"incr-save",    required_argument, 0, 'Y'},
    {"incr-load",    required_argument, 0, 'Z'},
    {"incr-header-save", required_argument, 0, 'H'},
#ifdef LEAN_DEBUG
    {"debug",        required_argument, 0, 'B'},
#endif
    {0, 0, 0, 0}
};

static char const * g_opt_str =
    "PdD:o:i:b:c:C:qgvVht:012j:012rR:M:012T:012ap:eE:Y:Z:H:"
#if defined(LEAN_MULTI_THREAD)
    "s:012"
#endif
; // NOLINT

namespace lean {
extern "C" obj_res lean_shell_main(obj_arg args, obj_arg shell_opts);
int run_shell_main(int argc, char* argv[], object_ref const & shell_opts) {
    list_ref<string_ref> args;
    while (argc > 0) {
        argc--;
        args = list_ref<string_ref>(string_ref(argv[argc]), args);
    }
    return get_io_uint32_result(lean_shell_main(
        args.steal(),
        shell_opts.to_obj_arg()
    ));
}

extern "C" object* lean_init_search_path();
void init_search_path() {
    consume_io_result(lean_init_search_path());
}

extern "C" obj_res lean_shell_options_mk(obj_arg);
object_ref mk_shell_options() {
    return object_ref(lean_shell_options_mk(box(0)));
}

extern "C" obj_res lean_shell_options_process(obj_arg shell_opts, uint32 opt, obj_arg opt_arg);
bool process_shell_option(object_ref & shell_opts, int opt, char const * optarg, int & rc) {
    auto optarg_ref = optarg ? mk_option_some(mk_string(optarg)) : mk_option_none();
    auto r = lean_shell_options_process(shell_opts.steal(), opt, optarg_ref);
    if (io_result_is_ok(r)) {
        shell_opts = object_ref(io_result_get_value(r), true);
        dec_ref(r);
        return false;
    } else {
        rc = unbox_uint32(io_result_get_error(r));
        dec_ref(r);
        return true;
    }
}

extern "C" uint8 lean_shell_options_get_run(obj_arg shell_opts);
bool get_shell_run(object_ref const & shell_opts) {
    return lean_shell_options_get_run(shell_opts.to_obj_arg());
}

extern "C" uint8 lean_shell_options_get_profiler(obj_arg shell_opts);
bool get_shell_profiler(object_ref const & shell_opts) {
    return lean_shell_options_get_profiler(shell_opts.to_obj_arg());
}

extern "C" uint32 lean_shell_options_get_num_threads(obj_arg shell_opts);
unsigned get_shell_num_threads(object_ref const & shell_opts) {
    return lean_shell_options_get_num_threads(shell_opts.to_obj_arg());
}
}

extern "C" object * lean_enable_initializer_execution();

namespace lean {
extern void (*g_lean_report_task_get_blocked_time)(std::chrono::nanoseconds);
}
static bool trace_task_get_blocked = getenv("LEAN_TRACE_TASK_GET_BLOCKED") != nullptr;
static void report_task_get_blocked_time(std::chrono::nanoseconds d) {
    if (has_no_block_profiling_task()) {
        report_profiling_time("blocked (unaccounted)", d);
        exclude_profiling_time_from_current_task(d);
        if (trace_task_get_blocked) {
            sstream ss;
            ss << "Task.get blocked for " << std::chrono::duration_cast<std::chrono::duration<float, std::milli>>(d).count() << "ms";
            // using a panic for reporting is a bit of a hack, but good enough for this
            // `lean`-specific use case
            lean_panic(ss.str().c_str(), /* force stderr */ true);
        }
    }
}

#ifdef LEAN_SINTER_ZYGOTE
#include <dirent.h>
#include <dlfcn.h>
#include <poll.h>
#include <sys/prctl.h>
#include <sys/signalfd.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unordered_map>

namespace {
// The runtime normally starts the libuv thread inside lean::initializer.
// The build server does only synchronous file IO until the child resumes.
static bool defer_uv;
extern "C" void __real_initialize_libuv();
extern "C" void __wrap_initialize_libuv() {
    if (!defer_uv) __real_initialize_libuv();
}

// The release links this wrapper only into the compiler. A successful read
// owns its regions, so hand each one out at most once per child. Check the
// entire pointer chain for split .olean and .ir files. A different import
// level, order, plugin or setup still goes through Lean's ordinary importer.
struct mapped_part {
    lean_object * result;
    std::vector<lean_object *> deps;
};
using region_map = std::unordered_map<std::string, mapped_part>;
static region_map * regions;
static bool preloading;
static std::mutex region_mutex;
extern "C" lean_object * __real_lean_compacted_region_read(lean_object *, lean_object *);
extern "C" lean_object * __wrap_lean_compacted_region_read(lean_object * path, lean_object * deps) {
    if (!regions) return __real_lean_compacted_region_read(path, deps);
    auto name = lean_string_cstr(path);
    if (preloading) {
        auto r = __real_lean_compacted_region_read(path, deps);
        if (lean_io_result_is_ok(r)) {
            lean_inc(r);
            lean_mark_mt(r);
            mapped_part part{r, {}};
            for (size_t i = 0; i < lean_array_size(deps); ++i)
                part.deps.push_back(lean_array_uget_borrowed(deps, i));
            regions->emplace(name, std::move(part));
        }
        return r;
    }
    {
        std::lock_guard<std::mutex> lock(region_mutex);
        auto it = regions->find(name);
        if (it != regions->end() && it->second.deps.size() == lean_array_size(deps)) {
            bool match = true;
            for (size_t i = 0; i < lean_array_size(deps); ++i)
                match &= it->second.deps[i] == lean_array_uget_borrowed(deps, i);
            if (match) {
                auto r = it->second.result;
                regions->erase(it);
                return r;
            }
        }
    }
    return __real_lean_compacted_region_read(path, deps);
}

extern "C" lean_object * lean_sinter_preload_imports(lean_object *);

bool single_threaded() {
    DIR * dir = opendir("/proc/self/task");
    if (!dir) return false;
    unsigned count = 0;
    while (auto entry = readdir(dir))
        if (entry->d_name[0] != '.') ++count;
    closedir(dir);
    return count == 1;
}

void preload_provider() {
    // Leave provider registration and its mutable caches to the interpreter.
    // An explicit override may refer to an arbitrary plugin with constructors.
    if (getenv("LEAN_SINTER_META_LIB")) return;
    char exe[4096];
    ssize_t n = readlink("/proc/self/exe", exe, sizeof(exe));
    if (n <= 0 || n >= static_cast<ssize_t>(sizeof(exe))) return;
    std::string path(exe, n);
    path.resize(path.rfind('/') + 1);
    dlopen((path + "../lib/lean/libsinter_meta_jit.so").c_str(), RTLD_NOW | RTLD_LOCAL);
}

struct job_request {
    std::vector<char> data;
    std::vector<char *> args;

    bool receive(int fd) {
        int fds[4];
        alignas(cmsghdr) char control[CMSG_SPACE(sizeof(fds))]{};
        data.resize(max_request);
        iovec io{data.data(), data.size()};
        msghdr msg{};
        msg.msg_iov = &io;
        msg.msg_iovlen = 1;
        msg.msg_control = control;
        msg.msg_controllen = sizeof(control);
        ssize_t n = recvmsg(fd, &msg, MSG_CMSG_CLOEXEC);
        auto c = CMSG_FIRSTHDR(&msg);
        if (n <= static_cast<ssize_t>(sizeof(uint32_t)) || (msg.msg_flags & (MSG_TRUNC | MSG_CTRUNC)) ||
            !c || c->cmsg_len != CMSG_LEN(sizeof(fds)) || c->cmsg_level != SOL_SOCKET ||
            c->cmsg_type != SCM_RIGHTS || data[n-1] != '\0') return false;
        memcpy(fds, CMSG_DATA(c), sizeof(fds));
        if (fchdir(fds[0]) < 0) return false;
        for (int i = 0; i < 3; ++i)
            if (dup2(fds[i+1], i) < 0) return false;
        for (int f : fds) close(f);
        uint32_t count;
        memcpy(&count, data.data(), sizeof(count));
        if (!count) return false;
        char * p = data.data() + sizeof(count);
        char * end = data.data() + n;
        for (uint32_t i = 0; i < count; ++i) {
            if (p >= end) return false;
            args.push_back(p);
            p += strlen(p) + 1;
        }
        args.push_back(nullptr);
        // The server's launcher supplies the installed worker if Lake didn't
        // override it. Everything else belongs to the individual invocation.
        std::string worker = getenv("LEAN_SINTER_WORKER") ? getenv("LEAN_SINTER_WORKER") : "";
        if (clearenv() != 0) return false;
        while (p < end) {
            char * eq = strchr(p, '=');
            if (!eq) return false;
            *eq = 0;
            if (setenv(p, eq+1, 1) != 0) return false;
            p = eq + 1 + strlen(eq+1) + 1;
        }
        if (!worker.empty() && setenv("LEAN_SINTER_WORKER", worker.c_str(), 0) != 0) return false;
        return true;
    }
};

// Only a worker returns to the option parser. Normal Lean compilation calls
// IO.Process.exit, so the parent reports waitpid status, including signals.
void serve_zygote(char const * path, char const * imports, job_request & job) {
    bool trace = getenv("LEAN_SINTER_ZYGOTE_TRACE");
    preload_provider();
    if (imports && *imports) {
        regions = new region_map;
        preloading = true;
        auto r = lean_sinter_preload_imports(lean_mk_string(imports));
        if (!lean_io_result_is_ok(r)) _exit(1);
        lean_dec(r);
        preloading = false;
        if (trace) std::cerr << "sinter-zygote: mapped " << regions->size() << " parts\n";
    }
    if (!single_threaded()) {
        std::cerr << "sinter-zygote: refusing to fork a multithreaded process\n";
        _exit(1);
    }
    sigset_t mask, original;
    sigemptyset(&mask);
    sigaddset(&mask, SIGCHLD);
    sigaddset(&mask, SIGTERM);
    if (sigprocmask(SIG_BLOCK, &mask, &original) < 0) _exit(1);
    int events = signalfd(-1, &mask, SFD_CLOEXEC);
    mode_t old = umask(0077);
    int listener = local_socket(path, true);
    umask(old);
    if (listener < 0 || events < 0 || listen(listener, 128) != 0) _exit(1);
    pid_t parent = getpid();
    int control = getenv("LEAN_SINTER_LAKE") ? STDIN_FILENO : -1;
    std::unordered_map<pid_t, int> clients;
    std::cout << "READY" << std::endl;
    for (;;) {
        std::vector<pollfd> fds{{control, POLLIN, 0}, {events, POLLIN, 0}, {listener, POLLIN, 0}};
        for (auto & [_, fd] : clients) fds.push_back({fd, 0, 0});
        if (poll(fds.data(), fds.size(), -1) < 0) {
            if (errno == EINTR) continue;
            break;
        }
        if (fds[0].revents) break;
        size_t index = 3;
        for (auto & [pid, fd] : clients) {
            if (fds[index++].revents & (POLLHUP | POLLERR)) kill(pid, SIGKILL);
        }
        if (fds[1].revents) {
            signalfd_siginfo sig;
            if (read(events, &sig, sizeof(sig)) != sizeof(sig) || sig.ssi_signo == SIGTERM) break;
            int status;
            pid_t pid;
            while ((pid = waitpid(-1, &status, WNOHANG)) > 0) {
                auto it = clients.find(pid);
                if (it == clients.end()) continue;
                uint8_t rc = WIFEXITED(status) ? WEXITSTATUS(status) : 128 + WTERMSIG(status);
                send(it->second, &rc, 1, MSG_NOSIGNAL);
                close(it->second);
                clients.erase(it);
            }
        }
        if (!(fds[2].revents & POLLIN)) continue;
        int fd = accept4(listener, nullptr, nullptr, SOCK_CLOEXEC);
        if (fd < 0) continue;
        if (!same_user(fd)) { close(fd); continue; }
        auto start = std::chrono::steady_clock::now();
        pid_t pid = fork();
        if (pid == 0) {
            if (prctl(PR_SET_PDEATHSIG, SIGKILL) || getppid() != parent) _exit(125);
            close(events);
            close(listener);
            for (auto & [_, other] : clients) close(other);
            if (sigprocmask(SIG_SETMASK, &original, nullptr) || !job.receive(fd)) _exit(125);
            close(fd);
            return;
        }
        if (pid < 0) { close(fd); continue; }
        if (trace) {
            auto us = std::chrono::duration_cast<std::chrono::microseconds>(
                std::chrono::steady_clock::now() - start);
            std::cerr << "sinter-zygote: fork " << pid << " " << us.count() << " us\n";
        }
        clients.emplace(pid, fd);
    }
    close(listener);
    unlink(path);
    for (auto & [pid, fd] : clients) {
        kill(pid, SIGKILL);
        close(fd);
    }
    while (waitpid(-1, nullptr, 0) > 0 || errno == EINTR) {}
    _exit(0);
}
}
#endif

extern "C" LEAN_EXPORT int lean_main(int argc, char ** argv) {
#ifdef LEAN_EMSCRIPTEN
    // When running in command-line mode under Node.js, we make system directories available in the virtual filesystem.
    // This mode is used to compile 32-bit oleans.
    EM_ASM(
        if ((typeof process === "undefined") || (process.release.name !== "node")) {
            throw new Error("The Lean command-line driver can only run under Node.js. For the embeddable WASM library, see lean_wasm.cpp.");
        }

        var lean_path = process.env["LEAN_PATH"];
        if (lean_path) {
            ENV["LEAN_PATH"] = lean_path;
        }

        // We cannot mount /, see https://github.com/emscripten-core/emscripten/issues/2040
        FS.mount(NODEFS, { root: "/home" }, "/home");
        FS.mount(NODEFS, { root: "/tmp" }, "/tmp");
        FS.chdir(process.cwd());
    );
#elif defined(LEAN_WINDOWS)
    // "best practice" according to https://docs.microsoft.com/en-us/windows/win32/api/errhandlingapi/nf-errhandlingapi-seterrormode
    SetErrorMode(SEM_FAILCRITICALERRORS);
    // properly formats Unicode characters on the Windows console
    // see https://github.com/leanprover/lean4/issues/4291
    SetConsoleOutputCP(CP_UTF8);
#endif
    auto init_start = std::chrono::steady_clock::now();
#ifdef LEAN_SINTER_ZYGOTE
    defer_uv = argc >= 2 && !strcmp(argv[1], "--sinter-zygote");
#endif
    lean::initializer init;
    second_duration init_time = std::chrono::steady_clock::now() - init_start;

    try {
        // Remark: This currently runs under `IO.initializing = true`.
        init_search_path();
    } catch (lean::throwable & ex) {
        std::cerr << "error: " << ex.what() << std::endl;
        return 1;
    }
    lean_enable_initializer_execution();
#ifdef LEAN_SINTER_ZYGOTE
    job_request job;
    if (defer_uv) {
        if (argc != 3 && !(argc == 5 && !strcmp(argv[3], "--preload-imports"))) return 2;
        serve_zygote(argv[2], argc == 5 ? argv[4] : nullptr, job);
        argc = static_cast<int>(job.args.size() - 1);
        argv = job.args.data();
        defer_uv = false;
        __real_initialize_libuv();
        init_search_path();
    }
#endif

    int rc;
    object_ref shell_opts;
    try {
        shell_opts = mk_shell_options();
        for (;;) {
            int c = getopt_long(argc, argv, g_opt_str, g_long_options, NULL);
            if (c == -1)
                break; // end of command line
            if (process_shell_option(shell_opts, c, optarg, rc))
                return rc; // option processing triggered an early exit
            if (get_shell_run(shell_opts))
                break; // stop consuming arguments after `--run`
        }
    } catch (lean::throwable & ex) {
        std::cerr << "error: " << ex.what() << std::endl;
        return 1;
    }

    lean::io_mark_end_initialization();

    if (get_shell_profiler(shell_opts)) {
        g_lean_report_task_get_blocked_time = report_task_get_blocked_time;
        report_profiling_time("initialization", init_time);
    }

    scoped_task_manager scope_task_man(get_shell_num_threads(shell_opts));

    int shell_rc = 1;
    // Do not rely on OS thread stack size, as for Lean executables
    run_with_thread_stack([&]() {
        try {
            shell_rc = run_shell_main(argc - optind, argv + optind, shell_opts);
        } catch (lean::throwable & ex) {
            std::cerr << ex.what() << "\n";
        } catch (std::bad_alloc & ex) {
            std::cerr << "out of memory" << std::endl;
        }
    });
    return shell_rc;
}
#endif // LEAN_SINTER_CLIENT
