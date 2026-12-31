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
#include <algorithm>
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

// Include ctime and inode so an atomic replacement with a preserved mtime also
// invalidates the checkpoint. Record every part actually read, including IR.
struct file_stamp {
    struct stat info{};
    bool valid;
    explicit file_stamp(char const * path): valid(stat(path, &info) == 0 && S_ISREG(info.st_mode)) {}
    bool matches(char const * path) const {
        file_stamp now(path);
        auto const & s = now.info;
        return valid && now.valid && info.st_dev == s.st_dev && info.st_ino == s.st_ino &&
            info.st_size == s.st_size && info.st_mtim.tv_sec == s.st_mtim.tv_sec &&
            info.st_mtim.tv_nsec == s.st_mtim.tv_nsec && info.st_ctim.tv_sec == s.st_ctim.tv_sec &&
            info.st_ctim.tv_nsec == s.st_ctim.tv_nsec;
    }
};
using dependencies = std::vector<std::pair<std::string, file_stamp>>;
static thread_local dependencies * recording;

// The release links this wrapper only into the compiler. A successful read
// owns its regions, so hand each one out at most once per child. Check the
// entire pointer chain for split .olean and .ir files. A different import
// level, order, plugin or setup still goes through Lean's ordinary importer.
struct mapped_part {
    lean_object * result;
    file_stamp stamp;
    std::vector<lean_object *> deps;
};
using region_map = std::unordered_map<std::string, mapped_part>;
static region_map * regions;
static bool preloading;
static size_t preloaded_count;
static std::mutex region_mutex;
extern "C" lean_object * __real_lean_compacted_region_read(lean_object *, lean_object *);
extern "C" lean_object * __wrap_lean_compacted_region_read(lean_object * path, lean_object * deps) {
    auto name = lean_string_cstr(path);
    if (!regions) {
        if (recording) recording->emplace_back(name, file_stamp(name));
        return __real_lean_compacted_region_read(path, deps);
    }
    if (preloading) {
        file_stamp stamp(name);
        auto r = __real_lean_compacted_region_read(path, deps);
        if (lean_io_result_is_ok(r)) {
            lean_inc(r);
            lean_mark_mt(r);
            mapped_part part{r, stamp, {}};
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
            if (match && it->second.stamp.matches(name)) {
                if (recording) recording->emplace_back(name, it->second.stamp);
                auto r = it->second.result;
                regions->erase(it);
                return r;
            }
        }
    }
    if (recording) recording->emplace_back(name, file_stamp(name));
    return __real_lean_compacted_region_read(path, deps);
}

// The importer may claim the complete toolchain prefix instead of replaying
// its dependency traversal. Never hand out a region twice in the same child.
static lean_object * claim_prefix(lean_object *) {
    std::lock_guard<std::mutex> lock(region_mutex);
    if (regions->size() != preloaded_count) return box(0);
    for (auto const & [name, part] : *regions)
        if (!part.stamp.matches(name.c_str())) return box(0);
    for (auto const & [name, part] : *regions) {
        if (recording) recording->emplace_back(name, part.stamp);
        lean_dec(part.result);
    }
    if (recording && getenv("LEAN_SINTER_ZYGOTE_TRACE"))
        std::cerr << "sinter-zygote: prefix hit " << regions->size() << " parts\n";
    regions->clear();
    return box(1);
}

extern "C" lean_object * lean_sinter_preload_imports(lean_object *, lean_object *);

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

extern "C" obj_res lean_sinter_plan(obj_arg, obj_arg, obj_arg, uint32_t);
extern "C" uint8_t lean_sinter_same_plan(obj_arg, obj_arg);
extern "C" obj_res lean_sinter_prepare(obj_arg);
extern "C" obj_res lean_sinter_valid_roots();
extern "C" obj_res lean_internal_get_option_overrides(obj_arg);
extern "C" uint32_t lean_internal_get_believer_trust_level(obj_arg);

struct import_key {
    object_ref plan;
    std::string env;

    bool matches(import_key const & other) const {
        return env == other.env && lean_sinter_same_plan(plan.to_obj_arg(), other.plan.to_obj_arg());
    }
};

bool install_environment(std::string const & env) {
    std::string worker = getenv("LEAN_SINTER_WORKER") ? getenv("LEAN_SINTER_WORKER") : "";
    if (clearenv() != 0) return false;
    for (auto p = env.data(); p < env.data() + env.size(); p += strlen(p) + 1) {
        auto eq = strchr(p, '=');
        if (!eq || setenv(std::string(p, eq - p).c_str(), eq+1, 1) != 0) return false;
    }
    return worker.empty() || setenv("LEAN_SINTER_WORKER", worker.c_str(), 0) == 0;
}

struct job_request {
    std::vector<char> data;
    std::vector<char *> args;
    std::string env;

    // Peeking leaves the entire packet and its descriptors queued for the leaf.
    // A request from another directory stays on the ordinary compiler path.
    bool receive(int fd, bool peek = false) {
        int fds[4];
        alignas(cmsghdr) char control[CMSG_SPACE(sizeof(fds))]{};
        data.resize(max_request);
        iovec io{data.data(), data.size()};
        msghdr msg{};
        msg.msg_iov = &io;
        msg.msg_iovlen = 1;
        msg.msg_control = control;
        msg.msg_controllen = sizeof(control);
        ssize_t n = recvmsg(fd, &msg, MSG_CMSG_CLOEXEC | (peek ? MSG_PEEK | MSG_DONTWAIT : 0));
        if (n < 0) return false;
        auto c = CMSG_FIRSTHDR(&msg);
        if (!c || c->cmsg_level != SOL_SOCKET || c->cmsg_type != SCM_RIGHTS) return false;
        auto bytes = c->cmsg_len - CMSG_LEN(0);
        memcpy(fds, CMSG_DATA(c), bytes);
        bool ok = bytes == sizeof(fds) && !(msg.msg_flags & (MSG_TRUNC | MSG_CTRUNC)) &&
            n > static_cast<ssize_t>(sizeof(uint32_t)) && data[n-1] == '\0';
        if (ok && peek) {
            struct stat cwd{}, here{};
            ok = fstat(fds[0], &cwd) == 0 && stat(".", &here) == 0 &&
                cwd.st_dev == here.st_dev && cwd.st_ino == here.st_ino;
        } else if (ok) {
            ok = fchdir(fds[0]) == 0;
            for (int i = 0; i < 3; ++i) ok = ok && dup2(fds[i+1], i) >= 0;
        }
        for (size_t i = 0; i < bytes / sizeof(int); ++i) close(fds[i]);
        if (!ok) return false;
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
        env.assign(p, end);
        return peek || install_environment(env);
    }

    bool classify(import_key & key) const {
        // Only the regular Lake invocation. Flags affecting options, trust,
        // plugins, snapshots, stdin or execution bypass the checkpoint.
        char const * file = nullptr;
        char const * setup = nullptr;
        for (size_t i = 1; args[i]; ++i) {
            auto a = args[i];
            if (!strcmp(a, "--json")) continue;
            if (!strcmp(a, "-o") || !strcmp(a, "-i") || !strcmp(a, "-b") ||
                !strcmp(a, "-c") || !strcmp(a, "-R")) {
                if (!args[++i]) return false;
            } else if (!strcmp(a, "--setup") && !setup) {
                if (!(setup = args[++i])) return false;
            } else if (*a != '-' && !file) {
                file = a;
            } else return false;
        }
        if (!file || !setup || !file_stamp(file).valid || !file_stamp(setup).valid) return false;
        object_ref r(lean_sinter_plan(mk_string(file), mk_string(setup),
            lean_internal_get_option_overrides(box(0)), lean_internal_get_believer_trust_level(box(0)) + 1));
        if (!io_result_is_ok(r.raw())) return false;
        auto opt = io_result_get_value(r.raw());
        if (is_scalar(opt)) return false;
        key.plan = object_ref(cnstr_get(opt, 0), true);
        key.env = env;
        return true;
    }
};

// A checkpoint that cannot handle a request returns the still unread
// connection to the root. A leaf discovering stale files retires the route.
bool pass_client(int channel, int client) {
    alignas(cmsghdr) char data[CMSG_SPACE(sizeof(client))]{};
    char marker = 0;
    iovec io{&marker, 1};
    msghdr msg{};
    msg.msg_iov = &io;
    msg.msg_iovlen = 1;
    msg.msg_control = data;
    msg.msg_controllen = sizeof(data);
    auto c = CMSG_FIRSTHDR(&msg);
    c->cmsg_level = SOL_SOCKET;
    c->cmsg_type = SCM_RIGHTS;
    c->cmsg_len = CMSG_LEN(sizeof(client));
    memcpy(CMSG_DATA(c), &client, sizeof(client));
    if (sendmsg(channel, &msg, MSG_NOSIGNAL | MSG_DONTWAIT) != 1) return false;
    close(client);
    return true;
}

int take_client(int channel) {
    int client;
    alignas(cmsghdr) char data[CMSG_SPACE(sizeof(client))]{};
    char marker;
    iovec io{&marker, 1};
    msghdr msg{};
    msg.msg_iov = &io;
    msg.msg_iovlen = 1;
    msg.msg_control = data;
    msg.msg_controllen = sizeof(data);
    if (recvmsg(channel, &msg, MSG_CMSG_CLOEXEC) != 1) return -1;
    if (marker == 'S') return -2;
    auto c = CMSG_FIRSTHDR(&msg);
    if (!c || c->cmsg_level != SOL_SOCKET || c->cmsg_type != SCM_RIGHTS ||
        c->cmsg_len != CMSG_LEN(sizeof(client))) return -1;
    memcpy(&client, CMSG_DATA(c), sizeof(client));
    return client;
}

using timer = std::chrono::steady_clock;
struct route {
    int channel;
    import_key key;
    timer::time_point used;
    bool draining = false;

    void retire() {
        // Continue receiving cold requests until this checkpoint drains its queue.
        shutdown(channel, SHUT_WR);
        draining = true;
    }
};

struct candidate {
    int fd;
    import_key key;
    timer::time_point deadline;
};

void preload_regions(char const * imports, bool trace) {
    if (!imports || !*imports) return;
    regions = new region_map;
    preloading = true;
    auto r = lean_sinter_preload_imports(lean_mk_string(imports),
        lean_alloc_closure(reinterpret_cast<void *>(claim_prefix), 1, 0));
    if (!lean_io_result_is_ok(r)) _exit(1);
    lean_dec(r);
    preloading = false;
    preloaded_count = regions->size();
    if (trace) std::cerr << "sinter-zygote: mapped " << regions->size() << " parts\n";
}

struct compiler_server {
    sigset_t mask, original;
    int events, listener, control;
    bool trace;
    char const * path = nullptr;
    std::unordered_map<pid_t, int> clients;
    std::vector<route> pool;
    std::vector<candidate> waiting;
    std::vector<import_key> recent;
    std::set<pid_t> checkpoints;
    dependencies files;
    unsigned served = 0;
    char const * pending_imports = nullptr;

    void close_inherited() {
        close(events);
        close(listener);
        for (auto & [_, fd] : clients) close(fd);
        for (auto & r : pool) close(r.channel);
        for (auto & w : waiting) close(w.fd);
    }

    bool reap() {
        signalfd_siginfo sig;
        if (read(events, &sig, sizeof(sig)) != sizeof(sig) || sig.ssi_signo == SIGTERM) return false;
        int status;
        pid_t pid;
        while ((pid = waitpid(-1, &status, WNOHANG)) > 0) {
            auto it = clients.find(pid);
            if (it == clients.end()) { checkpoints.erase(pid); continue; }
            uint8_t rc = WIFEXITED(status) ? WEXITSTATUS(status) : 128 + WTERMSIG(status);
            send(it->second, &rc, 1, MSG_NOSIGNAL);
            close(it->second);
            clients.erase(it);
        }
        return true;
    }

    // Only the leaf returns true. The parent reports the real exit status, even
    // when compilation calls IO.Process.exit or a client hangs up mid-job.
    bool spawn(int fd, job_request & job, import_key const * key = nullptr) {
        auto start = timer::now();
        pid_t parent = getpid();
        pid_t pid = fork();
        if (pid == 0) {
            if (prctl(PR_SET_PDEATHSIG, SIGKILL) || getppid() != parent) _exit(125);
            // Validate independently in each leaf. A large import graph can have
            // thousands of files. Serial stat walks here would block other forks.
            bool stale = false;
            if (key) {
                job_request peek;
                import_key request;
                stale = !valid() || !peek.receive(fd, true) || !peek.classify(request) ||
                    !request.matches(*key);
                if (stale) {
                    if (trace) std::cerr << "sinter-zygote: checkpoint stale " << parent << "\n";
                    send(listener, "S", 1, MSG_DONTWAIT | MSG_NOSIGNAL);
                } else if (served && trace) {
                    std::cerr << "sinter-zygote: checkpoint hit " << parent << "\n";
                }
            }
            close_inherited();
            if (sigprocmask(SIG_SETMASK, &original, nullptr) || !job.receive(fd)) _exit(125);
            close(fd);
            if (stale) {
                // Discard all inherited state before the job starts. Keep the
                // client connection in the waiting parent and the same PID.
                execv("/proc/self/exe", job.args.data());
                _exit(125);
            }
            return true;
        }
        if (pid < 0) { close(fd); return false; }
        if (trace) {
            auto us = std::chrono::duration_cast<std::chrono::microseconds>(timer::now() - start);
            std::cerr << "sinter-zygote: fork " << pid << " " << us.count() << " us\n";
        }
        clients.emplace(pid, fd);
        ++served;
        return false;
    }

    bool prepare(import_key const & key) {
        if (!install_environment(key.env)) return false;
        init_search_path();
        lean::io_mark_end_initialization();
        recording = &files;
        auto start = timer::now();
        object_ref r(lean_sinter_prepare(key.plan.to_obj_arg()));
        recording = nullptr;
        if (!io_result_is_ok(r.raw())) return false;
        if (trace) {
            auto us = std::chrono::duration_cast<std::chrono::microseconds>(timer::now() - start);
            std::cerr << "sinter-zygote: checkpoint "
                << (unbox(io_result_get_value(r.raw())) ? "finalized " : "deferred ")
                << getpid() << " " << files.size() << " parts " << us.count() << " us\n";
        }
        return true;
    }

    bool valid() {
        for (auto const & [name, stamp] : files)
            if (!stamp.matches(name.c_str())) return false;
        object_ref r(lean_sinter_valid_roots());
        return io_result_is_ok(r.raw()) && unbox(io_result_get_value(r.raw()));
    }

    // Each checkpoint has a dedicated channel. No leaf ever reads the channel
    // or inherits a sibling's client socket. On eviction finish outstanding jobs.
    void serve(job_request & job, import_key const * key = nullptr) {
        bool usable = key && prepare(*key);
        bool draining = false;
        auto mode = getenv("LAKE_SINTER_CHECKPOINTS");
        bool eager = mode && !strcmp(mode, "on");
        bool cache = !key && (eager || (mode && !strcmp(mode, "auto")));
        for (;;) {
            if (draining && clients.empty()) break;
            // Start the first Lake job from the small initial image. The
            // single-threaded parent prepares mappings for later jobs while
            // that child runs the ordinary importer in its own address space.
            if (pending_imports && (served || !checkpoints.empty())) {
                preload_regions(pending_imports, trace);
                if (!single_threaded()) _exit(1);
                pending_imports = nullptr;
            }
            std::vector<pollfd> fds{{control, POLLIN, 0}, {events, POLLIN, 0},
                {draining ? -1 : listener, POLLIN, 0}};
            for (auto & [_, fd] : clients) fds.push_back({fd, 0, 0});
            for (auto & r : pool) fds.push_back({r.channel, POLLIN, 0});
            int timeout = waiting.empty() ? -1 : 1;
            if (poll(fds.data(), fds.size(), timeout) < 0) {
                if (errno == EINTR) continue;
                break;
            }
            if (fds[0].revents) break;
            size_t index = 3;
            for (auto & [pid, fd] : clients)
                if (fds[index++].revents & (POLLHUP | POLLERR)) kill(pid, SIGKILL);
            if (fds[1].revents && !reap()) break;
            for (size_t i = pool.size(); i-- > 0;) {
                if (!fds[index+i].revents) continue;
                int fd = take_client(pool[i].channel);
                if (fd == -2) {
                    pool[i].retire();
                } else if (fd < 0) {
                    close(pool[i].channel);
                    pool.erase(pool.begin() + i);
                } else {
                    pool[i].retire();
                    if (spawn(fd, job)) return;
                }
            }
            if (key) {
                if (!fds[2].revents) continue;
                int fd = take_client(listener);
                if (fd < 0) { draining = true; continue; }
                if (!usable || !single_threaded()) {
                    if (!pass_client(listener, fd)) close(fd);
                    continue;
                }
                if (spawn(fd, job, key)) return;
                continue;
            }
            if (!waiting.empty() && waiting.front().deadline <= timer::now()) {
                int fd = waiting.front().fd;
                if (recent.size() == 16) recent.erase(recent.begin());
                recent.push_back(std::move(waiting.front().key));
                waiting.erase(waiting.begin());
                if (spawn(fd, job)) return;
            }
            if (!(fds[2].revents & POLLIN)) continue;
            int fd = accept4(listener, nullptr, nullptr, SOCK_CLOEXEC);
            if (fd < 0) continue;
            if (!same_user(fd)) { close(fd); continue; }
            if (cache) {
                pollfd incoming{fd, POLLIN, 0};
                job_request peek;
                import_key plan;
                if (poll(&incoming, 1, 2) > 0 && peek.receive(fd, true) && peek.classify(plan)) {
                    if (route_job(fd, std::move(plan), eager, job)) return;
                    continue;
                }
            }
            if (spawn(fd, job)) return;
        }
        for (auto & [pid, fd] : clients) {
            kill(pid, SIGKILL);
            close(fd);
        }
        for (auto & r : pool) close(r.channel);
        if (!key) {
            unlink(path);
            // Checkpoints may still be importing, with no jobs dispatched yet.
            for (auto & pid : checkpoints) kill(pid, SIGKILL);
        }
        while (waitpid(-1, nullptr, 0) > 0 || errno == EINTR) {}
        _exit(0);
    }

    bool route_job(int fd, import_key key, bool eager, job_request & job) {
        for (auto & r : pool) {
            if (!eager && !r.draining && timer::now() - r.used > std::chrono::seconds(1))
                r.retire();
            if (!r.draining && key.matches(r.key)) {
                r.used = timer::now();
                if (pass_client(r.channel, fd)) return false;
                return spawn(fd, job);
            }
        }
        // Give concurrently submitted siblings a short window to pair up.
        // A singleton doesn't retain a private copy of its entire import graph.
        auto peer = std::find_if(waiting.begin(), waiting.end(),
            [&](auto & w) { return key.matches(w.key); });
        if (!eager && peer == waiting.end() && std::none_of(recent.begin(), recent.end(),
                [&](auto & prior) { return key.matches(prior); })) {
            waiting.push_back({fd, std::move(key), timer::now() + std::chrono::milliseconds(3)});
            return false;
        }
        // Bound both live and retiring checkpoints. Auto mode favors small
        // working sets, especially for long chains with isolated sibling pairs.
        size_t limit = eager ? 4 : 2;
        size_t active = 0;
        route * oldest = nullptr;
        for (auto & r : pool) {
            if (r.draining) continue;
            ++active;
            if (!oldest || r.used < oldest->used) oldest = &r;
        }
        if (oldest && active >= limit) oldest->retire();
        int pair[2];
        if (pool.size() >= limit * 2 || !single_threaded() ||
            socketpair(AF_UNIX, SOCK_SEQPACKET | SOCK_CLOEXEC, 0, pair) < 0)
            return spawn(fd, job);
        pid_t parent = getpid();
        pid_t pid = fork();
        if (pid == 0) {
            if (prctl(PR_SET_PDEATHSIG, SIGKILL) || getppid() != parent) _exit(125);
            close_inherited();
            close(pair[0]);
            close(fd);
            int signals = signalfd(-1, &mask, SFD_CLOEXEC);
            if (signals < 0) _exit(125);
            compiler_server child{mask, original, signals, pair[1], -1, trace};
            child.serve(job, &key);
            return true;
        }
        close(pair[1]);
        if (pid < 0) { close(pair[0]); return spawn(fd, job); }
        checkpoints.insert(pid);
        pool.push_back({pair[0], std::move(key), timer::now()});
        if (peer != waiting.end() && pass_client(pair[0], peer->fd)) waiting.erase(peer);
        if (pass_client(pair[0], fd)) return false;
        return spawn(fd, job);
    }
};

struct zygote_endpoint {
    sigset_t mask, original;
    int events, listener;
    int control = -1;

    void open(char const * path) {
        sigemptyset(&mask);
        sigaddset(&mask, SIGCHLD);
        sigaddset(&mask, SIGTERM);
        if (sigprocmask(SIG_BLOCK, &mask, &original) < 0) _exit(1);
        events = signalfd(-1, &mask, SFD_CLOEXEC);
        if (events < 0) _exit(1);
        mode_t old = umask(0077);
        listener = local_socket(path, true);
        umask(old);
        if (listener < 0 || listen(listener, 128) != 0) _exit(1);
        std::cout << "READY" << std::endl;
    }

    // Lake can finish an up-to-date build without ever invoking Lean. Keep
    // the first request queued with its descriptors until the server takes it.
    void await_demand(char const * path) {
        control = STDIN_FILENO;
        open(path);
        pollfd fds[] = {{control, POLLIN, 0}, {events, POLLIN, 0}, {listener, POLLIN, 0}};
        int n;
        do { n = poll(fds, 3, -1); } while (n < 0 && errno == EINTR);
        if (n < 0 || fds[0].revents || fds[1].revents || !(fds[2].revents & POLLIN)) {
            unlink(path);
            _exit(n < 0 ? 1 : 0);
        }
    }
};

void serve_zygote(zygote_endpoint & ep, char const * path, char const * imports, job_request & job) {
    bool trace = getenv("LEAN_SINTER_ZYGOTE_TRACE");
    preload_provider();
    bool defer_imports = ep.control >= 0;
    if (!defer_imports) preload_regions(imports, trace);
    if (!single_threaded()) {
        std::cerr << "sinter-zygote: refusing to fork a multithreaded process\n";
        _exit(1);
    }
    if (ep.control < 0) ep.open(path);
    compiler_server server{ep.mask, ep.original, ep.events, ep.listener, ep.control, trace, path};
    if (defer_imports) server.pending_imports = imports;
    server.serve(job);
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
#ifdef LEAN_SINTER_ZYGOTE
    zygote_endpoint endpoint;
    defer_uv = argc >= 2 && !strcmp(argv[1], "--sinter-zygote");
    if (defer_uv) {
        if (argc != 3 && !(argc == 5 && !strcmp(argv[3], "--preload-imports"))) return 2;
        if (getenv("LEAN_SINTER_LAKE")) endpoint.await_demand(argv[2]);
    }
#endif
    auto init_start = std::chrono::steady_clock::now();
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
        serve_zygote(endpoint, argv[2], argc == 5 ? argv[4] : nullptr, job);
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
