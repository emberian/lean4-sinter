/*
Copyright (c) 2026 Sinter contributors. Apache 2.0.
Optional Linux resident reducer. This header is private to type_checker.cpp.
*/
#pragma once
#include <cstdio>
#include <string>
#if defined(__linux__) && defined(__x86_64__)
#include <array>
#include <atomic>
#include <cerrno>
#include <climits>
#include <cstring>
#include <cstdlib>
#include <csignal>
#include <limits>
#include <mutex>
#include <shared_mutex>
#include <chrono>
#include <unordered_map>
#include <unordered_set>
#include <poll.h>
#include <spawn.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/un.h>
#include <sys/wait.h>
#include <unistd.h>
#endif

namespace lean::sinter {
static thread_local bool in_stock = false;
// Set while an open pair is rechecked locally. Closed subterms can still be settled.
static thread_local bool no_open = false;
// Set within a budgeted comparison of closed naturals. It covers every nested one.
static thread_local bool in_nat = false;
static thread_local unsigned * fuel = nullptr;
struct exhausted {};
static inline void tick() {
    if (fuel) {
        if (!*fuel) throw exhausted{};
        --*fuel;
    }
}

static bool ground(expr const & e) {
    return !has_fvar(e) && !has_loose_bvars(e) && !has_mvar(e) && !has_univ_param(e);
}

#if defined(__linux__) && defined(__x86_64__)
// Only the provider shipped with this executable may settle conversions.
// Resolve the executable independently of argv, PATH and LEAN_SYSROOT.
// Always spawn the installation path, never a caller-controlled alias.
static std::string bundled_worker(char const * requested) {
    char exe[PATH_MAX], provider[PATH_MAX], actual[PATH_MAX];
    if (!realpath("/proc/self/exe", exe)) return {};
    std::string path(exe);
    path.resize(path.rfind('/'));
    path += "/../providers/bin/sinterc";
    if (!realpath(path.c_str(), provider) || !realpath(requested, actual) ||
        std::string(provider) != actual) return {};
    return provider;
}

// Authenticate the connected endpoint before disclosing a quotation. The
// procfs link names the actual executable, independently of argv and PATH.
static int connect_worker(char const * socket_path, char const * provider) {
    sockaddr_un addr{};
    addr.sun_family = AF_UNIX;
    if (std::strlen(socket_path) >= sizeof addr.sun_path) return -1;
    std::strcpy(addr.sun_path, socket_path);
    int fd = socket(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC | SOCK_NONBLOCK, 0);
    if (fd < 0) return -1;
    ucred cred{};
    socklen_t size = sizeof cred;
    if (!connect(fd, reinterpret_cast<sockaddr *>(&addr), sizeof addr) &&
        !getsockopt(fd, SOL_SOCKET, SO_PEERCRED, &cred, &size) &&
        size == sizeof cred && cred.uid == geteuid() && cred.pid > 0) {
        char proc[64], exe[PATH_MAX];
        std::snprintf(proc, sizeof proc, "/proc/%d/exe", cred.pid);
        auto n = readlink(proc, exe, sizeof exe);
        struct stat peer{}, bundled{};
        if (n > 0 && static_cast<size_t>(n) == std::strlen(provider) &&
            !std::memcmp(exe, provider, n) && !stat(proc, &peer) && !stat(provider, &bundled) &&
            peer.st_dev == bundled.st_dev && peer.st_ino == bundled.st_ino)
            return fd;
    }
    close(fd);
    return -1;
}

using word = uint32_t;
struct unsupported {};
struct refused { name reason; };
struct slab {
    std::string data;
    word count = 0;
    word row() {
        if (count >= 0xffffff) throw unsupported{};
        return count++;
    }
    void put(size_t n) {
        if (n > UINT32_MAX || data.size() > (1u << 26)) throw unsupported{};
        word w = n;
        data.append(reinterpret_cast<char const *>(&w), sizeof(w));
    }
};
using declarations = std::unordered_map<name,constant_info,name_hash_fn>;

static bool panic_head(name const & n) {
    return n == name("panicCore") || n == name("panic") || n == name("panicWithPos") ||
        n == name("panicWithPosWithDecl") || n == name("lcUnreachable");
}

// Audit every original edge before proof erasure, including
// let values, proof terms, types, opaque bodies and discarded panic arguments.
// These identities are cached separately: audited does not mean executable.
class audit {
    environment const & env;
    declarations const & previous;
    // Follow the local type and let value. Quotation keeps the fvar rigid.
    local_ctx const * context;
    std::unordered_set<name,name_hash_fn> seen;
    std::vector<name> vars;
    std::vector<name> todo;
    void need(name const & n) {
        if (previous.count(n) || added.count(n)) return;
        auto d = env.find(n);
        if (!d || (context && d->is_opaque())) throw refused{n};
        if (d->is_axiom() && n != name("propext") && n != name{"Quot","sound"} &&
            n != name{"Classical","choice"} && !(n == name("lcUnreachable") && d->is_unsafe()))
            throw refused{n};
        added.emplace(n,*d);
        todo.push_back(n);
    }
    void scan(expr const & e) {
        for_each(e,[&](expr const & t) {
            if (context && is_fvar(t) && seen.insert(fvar_name(t)).second)
                vars.push_back(fvar_name(t));
            if (is_const(t)) need(const_name(t));
            if (is_proj(t)) need(proj_sname(t));
            return true;
        });
    }
public:
    declarations added;
    audit(environment const & e, declarations const & prev, local_ctx const * ctx):
        env(e), previous(prev), context(ctx) {}
    void check(expr const & e, expr const * rhs, b_obj_arg spines) {
        scan(e);
        if (rhs) scan(*rhs);
        // The worker sees fresh locals. Also audit every original spine,
        // including dependencies hidden in an argument of a metavariable.
        if (spines)
            for (size_t i = 0; i < lean_array_size(spines); ++i)
                scan(expr(lean_array_get_core(spines,i),true));
        for (size_t i = 0; i < vars.size(); ++i) {
            auto d = context->find_local_decl(vars[i]);
            if (!d || has_mvar(d->get_type())) throw unsupported{};
            scan(d->get_type());
            if (auto v = d->get_value()) {
                if (has_mvar(*v)) throw unsupported{};
                scan(*v);
            }
        }
        for (size_t i = 0; i < todo.size(); ++i) {
            auto d = added.at(todo[i]);
            scan(d.get_type());
            if (d.has_value(true)) scan(d.get_value(true));
            if (d.is_constructor()) need(d.to_constructor_val().get_induct());
            if (d.is_inductive()) {
                for (auto const & n : d.to_inductive_val().get_all()) need(n);
                for (auto const & n : d.to_inductive_val().get_cnstrs()) need(n);
            }
            if (d.is_recursor()) {
                for (auto const & n : d.to_recursor_val().get_all()) need(n);
                for (auto const & r : d.to_recursor_val().get_rules()) {
                    need(r.get_cnstr());
                    scan(r.get_rhs());
                }
            }
        }
    }
};

// One independent MACHKENV v1 DAG per delta. The first declaration is
// the ephemeral root. References to previously acknowledged names are
// resolved by the receiver. Never ask the elaborator for compiled bodies.
class quotation {
    environment const & env;
    declarations const & sent;
    std::vector<name> todo;
    static constexpr size_t root = std::numeric_limits<size_t>::max();
    std::vector<size_t> parent;
    size_t current = root;
    std::unordered_set<name,name_hash_fn> queued;
    std::unordered_map<name,word,name_hash_fn> ns;
    std::unordered_map<object *,word> es, ls, lls, ss;
    slab strings, bigs, nms, lvls, lists, decl;
    void need(name const & n) {
        if (!sent.count(n) && queued.insert(n).second) {
            todo.push_back(n);
            parent.push_back(current);
        }
    }
    word str(string_ref const & s) {
        auto [it,fresh] = ss.emplace(s.raw(), strings.count);
        if (!fresh) return it->second;
        strings.row();
        bool ascii = s.num_bytes() == s.length();
        strings.data += static_cast<char>(!ascii);
        strings.put(s.length());
        if (ascii) strings.data.append(s.data(), s.num_bytes());
        else {
            auto p = reinterpret_cast<unsigned char const *>(s.data());
            auto end = p + s.num_bytes();
            while (p < end) {
                word c = *p++;
                if (c >= 128) {
                    int more = c < 224 ? 1 : c < 240 ? 2 : 3;
                    c &= 63 >> more;
                    while (more--) {
                        if (p == end) throw unsupported{};
                        c = c * 64 + (*p++ & 63);
                    }
                }
                strings.put(c);
            }
        }
        return it->second;
    }
    static bool big(nat const & n) { return !n.is_small() || n.get_small_value() > UINT32_MAX; }
    word num(nat n) {
        if (!big(n)) return n.get_small_value();
        auto i = bigs.row();
        nat radix(1ull << 32);
        std::vector<word> limbs;
        while (!n.is_zero()) {
            if (limbs.size() >= 4096) throw unsupported{};
            limbs.push_back((n % radix).get_small_value());
            n = n / radix;
        }
        bigs.put(limbs.size());
        for (auto w : limbs) bigs.put(w);
        return i;
    }
    word nm(name const & n, unsigned depth = 0) {
        auto it = ns.find(n);
        if (it != ns.end()) return it->second;
        if (depth > 1024) throw unsupported{};
        word tag = 0, pre = 0, arg = 0;
        if (!n.is_anonymous()) {
            pre = nm(n.get_prefix(), depth + 1);
            if (n.is_string()) { tag = 1; arg = str(n.get_string()); }
            else { tag = big(n.get_numeral()) ? 3 : 2; arg = num(n.get_numeral()); }
        }
        nms.put(tag); nms.put(pre); nms.put(arg);
        return ns.emplace(n,nms.row()).first->second;
    }
    word lvl(level const & l, unsigned depth = 0) {
        auto it = ls.find(l.raw());
        if (it != ls.end()) return it->second;
        if (depth > 1024 || l.is_mvar()) throw unsupported{};
        word a = 0, b = 0;
        if (l.is_succ()) b = lvl(succ_of(l),depth+1);
        if (l.is_param()) b = nm(param_id(l));
        if (l.is_max() || l.is_imax()) { a = lvl(level_lhs(l),depth+1); b = lvl(level_rhs(l),depth+1); }
        lvls.put((a << 8) | static_cast<word>(l.kind())); lvls.put(b);
        return ls.emplace(l.raw(),lvls.row()).first->second;
    }
    word list(levels const & us) {
        auto [it,fresh] = lls.emplace(us.raw(),lists.count);
        if (fresh) {
            lists.row(); lists.put(length(us));
            for (auto const & l : us) lists.put(lvl(l));
        }
        return it->second;
    }
    // Open binders with the *original* types and values. The same BVar
    // node can occur under unrelated telescopes, so only memoize closed
    // subterms. Never feed a partially erased term back to the checker.
    // The graph ABI keeps every argument slot but reads neither type
    // annotations nor binder names. Rule RHSs are kernel-generated
    // telescopes over the motives, alternatives and constructor fields.
    bool compact, exact, rule_rhs = false;
    buffer<expr> locals;
    local_ctx ctx;
    name_generator fresh;
    type_checker checker;
    expr erased = mk_sort(mk_level_zero());
    // A Pi has sort zero exactly when its codomain has sort zero.
    // Levels cannot depend on term arguments. Test a constant head once
    // at its actual universe instance instead of instantiating every
    // prefix of a large application or deep chain of lets.
    std::unordered_map<object *,bool> proof_heads;
    bool irrelevant(expr const & e) {
        expr const * t = &e;
        while (is_lambda(*t) || is_let(*t) || is_mdata(*t)) {
            if (is_lambda(*t)) t = &binding_body(*t);
            else if (is_let(*t)) t = &let_body(*t);
            else t = &mdata_expr(*t);
        }
        auto const & head = get_app_fn(*t);
        if (is_const(head)) {
            auto it = proof_heads.find(head.raw());
            if (it != proof_heads.end()) return it->second;
            expr type = checker.infer(head);
            auto const * result = &type;
            while (is_pi(*result)) result = &binding_body(*result);
            bool erase = (compact && is_sort(*result)) || checker.is_prop(type);
            return proof_heads.emplace(head.raw(),erase).first->second;
        }
        if (is_sort(head) || is_pi(head) || is_lit(head) || (compact && rule_rhs)) return false;
        if (!has_loose_bvars(e)) return checker.is_prop(checker.infer(e));
        type_checker local(env,ctx);
        return local.is_prop(local.infer(instantiate_rev(e,locals)));
    }
    word under(expr const & e, unsigned depth) {
        if (exact || (compact && rule_rhs)) return ex(is_let(e) ? let_body(e) : binding_body(e),depth+1);
        flet<local_ctx> save(ctx,ctx);
        expr x = is_let(e) ?
            ctx.mk_local_decl(fresh,let_name(e),instantiate_rev(let_type(e),locals),
                              instantiate_rev(let_value(e),locals)) :
            ctx.mk_local_decl(fresh,binding_name(e),instantiate_rev(binding_domain(e),locals),binding_info(e));
        locals.push_back(x);
        word result = ex(is_let(e) ? let_body(e) : binding_body(e),depth+1);
        locals.pop_back();
        return result;
    }
    word ex(expr const & e, unsigned depth = 0, bool spine = false) {
        auto it = es.find(e.raw());
        if (it != es.end()) return it->second;
        if (depth > 4096) throw unsupported{};
        auto sub = [&](expr const & a) { return ex(a,depth+1); };
        if (compact && (is_pi(e) || (is_sort(e) && !is_eqp(e,erased)))) return sub(erased);
        if (!exact && !spine && (is_app(e) || is_lambda(e) || is_const(e) || is_let(e) || is_proj(e)) && irrelevant(e))
            return sub(erased);
        if (!exact && is_app(e) && is_const(get_app_fn(e)) && panic_head(const_name(get_app_fn(e))))
            return sub(get_app_fn(e));
        word tag, a = 0, b = 0, c = 0;
        switch (e.kind()) {
        case expr_kind::MData: return sub(mdata_expr(e));
        case expr_kind::BVar: tag = big(bvar_idx(e)) << 8; a = num(bvar_idx(e)); break;
        case expr_kind::FVar:
            if (!exact || current != root) throw unsupported{};
            tag = 1; a = nm(fvar_name(e)); break;
        case expr_kind::Sort: tag = 2; a = lvl(sort_level(e)); break;
        case expr_kind::Const:
            tag = 3; need(const_name(e)); a = nm(const_name(e)); b = list(compact ? levels() : const_levels(e)); break;
        case expr_kind::App: tag = 4; a = ex(app_fn(e),depth+1,true); b = sub(app_arg(e)); break;
        case expr_kind::Lambda: case expr_kind::Pi:
            tag = is_lambda(e) ? 5 : 6;
            a = nm(compact ? name() : binding_name(e)); b = sub(compact ? erased : binding_domain(e)); c = under(e,depth); break;
        case expr_kind::Let:
            tag = 7 | (nm(compact ? name() : let_name(e)) << 8);
            a = sub(compact ? erased : let_type(e)); b = sub(let_value(e)); c = under(e,depth); break;
        case expr_kind::Lit:
            if (is_string_lit(e)) { tag = 9; a = str(lit_value(e).get_string()); }
            else { auto & v = lit_value(e).get_nat(); tag = 8 | (big(v) << 8); a = num(v); }
            break;
        case expr_kind::Proj:
            tag = 10 | (big(proj_idx(e)) << 8); need(proj_sname(e));
            a = nm(proj_sname(e)); b = num(proj_idx(e)); c = sub(proj_expr(e)); break;
        default: throw unsupported{};
        }
        exprs.put(tag); exprs.put(a); exprs.put(b); exprs.put(c);
        word idx = exprs.row();
        if (exact || !has_loose_bvars(e)) es.emplace(e.raw(),idx);
        return idx;
    }
    void putNames(names const & xs, bool follow = true) {
        decl.put(length(xs));
        for (auto const & x : xs) { if (follow) need(x); decl.put(nm(x)); }
    }
    void common(constant_info const & d) {
        decl.put(nm(d.get_name()));
        putNames(d.get_lparams(),false);
        if (compact && d.is_inductive()) {
            // Keep the result universe for the singleton-elimination guard.
            auto type = &d.get_type();
            while (is_pi(*type)) type = &binding_body(*type);
            if (!is_sort(*type)) throw unsupported{};
            // Sort nodes also occur in erased argument slots. Do not reuse
            // their expression cache here.
            exprs.put(2); exprs.put(lvl(sort_level(*type))); exprs.put(0); exprs.put(0);
            decl.put(exprs.row());
        } else {
            decl.put(ex(compact ? erased : d.get_type()));
        }
    }
    constant_info fetch(name const & n) {
        auto d = env.find(n);
        if (!d || (d->is_unsafe() && n != name("lcUnreachable"))) throw unsupported{};
        for (name const * k = &n; !k->is_anonymous(); k = &k->get_prefix()) {
            // The compiler compares some builtins via dotted names.
            if (k->is_string()) {
                auto const & part = k->get_string();
                auto text = part.to_std_string();
                if (text.find('.') != std::string::npos || text.find('\0') != std::string::npos ||
                    text.size() != part.num_bytes()) throw unsupported{};
            }
        }
        added.emplace(d->get_name(), *d);
        return *d;
    }
    void emit(name const & n) {
        if (added.count(n)) return;
        auto d = fetch(n);
        if (d.is_constructor()) {
            added.erase(n);
            need(d.to_constructor_val().get_induct());
            return;
        }
        if (!exact && panic_head(n) && (d.is_definition() || (n == name("lcUnreachable") && d.is_unsafe()))) return;
        if (!exact && n == name{"System","Platform","getNumBits"} && d.is_opaque() && sizeof(size_t) == 8) {
            need(name{"Subtype","mk"});
            return;
        }
        if (d.is_axiom() || d.is_opaque()) throw refused{n};
        // The kernel itself has literal reductions for these operations.
        // The recipient recognizes exactly these structural names.
        if (!exact && d.is_definition() && d.to_definition_val().get_safety() == definition_safety::safe &&
            n.is_string() && n.get_prefix() == name("Nat")) {
            auto op = n.get_string().to_std_string();
            if (op == "shiftLeft" || op == "shiftRight" || op == "land" || op == "lor" ||
                op == "xor" || op == "mod" || op == "div") return;
        }
        decl.row();
        if (d.is_definition() || d.is_theorem()) {
            if (d.is_definition() && d.to_definition_val().get_safety() != definition_safety::safe)
                throw unsupported{};
            decl.put(d.is_theorem()); common(d); decl.put(ex(d.is_theorem() ? erased : d.get_value()));
            if (d.is_definition()) { decl.put(0); decl.put(0); }
        } else if (d.is_inductive()) {
            decl.put(2);
            auto const & all = d.to_inductive_val().get_all();
            decl.put(length(all));
            std::vector<name> ctors;
            for (auto const & k : all) {
                auto t = fetch(k);
                if (!t.is_inductive()) throw unsupported{};
                auto const & v = t.to_inductive_val();
                common(t); putNames(all); putNames(v.get_cnstrs());
                decl.put(v.get_nparams()); decl.put(v.get_nindices()); decl.put(2*v.get_nnested()+v.is_rec());
                for (auto const & x : v.get_cnstrs()) ctors.push_back(x);
            }
            decl.put(ctors.size());
            for (auto const & k : ctors) {
                auto t = fetch(k);
                if (!t.is_constructor()) throw unsupported{};
                auto const & v = t.to_constructor_val();
                common(t); decl.put(nm(v.get_induct())); decl.put(v.get_cidx());
                decl.put(v.get_nparams()); decl.put(v.get_nfields());
            }
            decl.put(0);
        } else if (d.is_recursor()) {
            auto const & r = d.to_recursor_val();
            decl.put(3); common(d); putNames(r.get_all());
            decl.put(r.get_nparams()); decl.put(r.get_nindices()); decl.put(r.get_nmotives());
            decl.put(r.get_nminors()); decl.put(length(r.get_rules()));
            flet<bool> rules(rule_rhs,true);
            for (auto const & rule : r.get_rules()) {
                need(rule.get_cnstr()); decl.put(nm(rule.get_cnstr()));
                decl.put(rule.get_nfields()); decl.put(ex(rule.get_rhs()));
            }
            decl.put(r.is_k());
        } else if (d.is_quot()) {
            if (!env.is_quot_initialized()) throw unsupported{};
            word kind;
            if (n == name("Quot")) kind = 0;
            else if (n == name{"Quot","mk"}) kind = 1;
            else if (n == name{"Quot","lift"}) kind = 2;
            else if (n == name{"Quot","ind"}) kind = 3;
            else throw unsupported{};
            decl.put(4); common(d); decl.put(kind);
        } else {
            throw refused{n};
        }
    }
public:
    declarations added;
    slab exprs;
    quotation(environment const & e, declarations const & prev, bool use_compact, bool pair):
        env(e), sent(prev), compact(!pair && use_compact), exact(pair), checker(e) {}
    // The path is used only to decline subsequent probes. A negative
    // entry can never supply a Bool or populate the kernel WHNF cache.
    std::vector<constant_info> refusalPath() const {
        std::vector<constant_info> result;
        for (size_t i = current; i != root; i = parent[i]) {
            result.push_back(env.get(todo[i]));
            mark_mt(result.back().raw());
        }
        return result;
    }
    std::string encode(expr const & goal, expr const * rhs) {
        auto valid = [&](name const & n, size_t i) {
            auto d = env.find(n);
            return d && d->is_constructor() && d->to_constructor_val().get_induct() == name("Bool") &&
                   d->to_constructor_val().get_cidx() == i && !d->to_constructor_val().get_nfields();
        };
        auto type = env.find(name("Bool"));
        if (!type || !type->is_inductive() || type->get_num_lparams() ||
            type->to_inductive_val().get_ncnstrs() != 2 ||
            !valid(name{"Bool","false"},0) || !valid(name{"Bool","true"},1))
            throw unsupported{};
        // An open frame uses the two expression slots of a private envelope.
        // Neither the envelope nor any of its locals enters the declaration index.
        expr ty = mk_const(name("Bool"));
        decl.row(); decl.put(0);
        decl.put(nm(name(exact ? "_sinterKernelOpen" : compact ? "_sinterKernelGraph" : "_sinterKernelGoal")));
        decl.put(0);
        if (!exact) need(name("Bool"));
        decl.put(ex(exact ? goal : ty,0,true)); decl.put(ex(rhs ? *rhs : goal)); decl.put(0); decl.put(0);
        for (current = 0; current < todo.size(); ++current) {
            name n = todo[current];
            emit(n);
        }
        slab frame;
        slab const * parts[] = {&strings,&bigs,&nms,&lvls,&lists,&exprs,&decl};
        frame.data = "MACHKENV"; frame.put(1);
        for (auto s : parts) frame.put(s->count);
        frame.put(0); frame.put(0);
        for (auto s : parts) frame.data += s->data;
        if (frame.data.size() > (1u << 26)) throw unsupported{};
        return std::to_string(frame.data.size()) + "\n" + frame.data;
    }
};
// The fast equations in CicDefEq assume the ordinary Init operations.
// Check their defining instances with fresh, rigid parameters in this
// environment. Cached declarations are pinned and revalidated on each delta.
// Nat literal arithmetic is a primitive of type_checker::reduce_nat.
static void check_equations(environment const & env, declarations const & added) {
    if (added.empty()) return;
    level u = mk_univ_param(name("u"));
    local_ctx ctx;
    name_generator gen;
    auto var = [&](expr const & ty) { return ctx.mk_local_decl(gen,name(),ty); };
    expr b = mk_const(name("Bool")), f = mk_const(name{"Bool","false"}), t = mk_const(name{"Bool","true"});
    expr a = var(mk_sort(mk_succ(u))), x = var(a);
    expr list = mk_app(mk_const(name("List"),{u}),a);
    expr nil = mk_app(mk_const(name{"List","nil"},{u}),a);
    expr cons = mk_app(mk_const(name{"List","cons"},{u}),a,x);
    expr xs = var(list), ys = var(list), p = var(mk_pi(name(),a,b)), z = var(b);
    expr m = var(mk_pi(name(),b,mk_sort(u))), l = var(mk_app(m,f)), r = var(mk_app(m,t));
    auto eq = [&](expr const & left, expr const & right) {
        type_checker tc(env,ctx);
        if (!tc.is_def_eq(tc.check(left),tc.check(right)) || !tc.is_def_eq(left,right))
            throw unsupported{};
    };
    expr both = mk_const(name{"Bool","and"});
    if (added.count(name{"Bool","and"}) || added.count(name{"List","all"})) {
        eq(mk_app(both,f,z),f);
        eq(mk_app(both,t,z),z);
    }
    if (added.count(name{"List","append"})) {
        expr app = mk_app(mk_const(name{"List","append"},{u}),a);
        eq(mk_app(app,nil,ys),ys);
        eq(mk_app(app,mk_app(cons,xs),ys),mk_app(cons,mk_app(app,xs,ys)));
    }
    if (added.count(name{"List","all"})) {
        expr all = mk_app(mk_const(name{"List","all"},{u}),a);
        eq(mk_app(all,nil,p),t);
        eq(mk_app(all,mk_app(cons,xs),p),mk_app(both,mk_app(p,x),mk_app(all,xs,p)));
    }
    expr nat_ty = mk_const(name("Nat")), zero = mk_lit(literal(nat(0)));
    expr succ = mk_const(name{"Nat","succ"});
    if (added.count(name{"List","length"})) {
        expr len = mk_app(mk_const(name{"List","length"},{u}),a);
        eq(mk_app(len,nil),zero);
        eq(mk_app(len,mk_app(cons,xs)),mk_app(succ,mk_app(len,xs)));
    }
    if (added.count(name{"List","map"}) || added.count(name{"List","foldl"})) {
        level v = mk_univ_param(name("v"));
        expr c = var(mk_sort(mk_succ(v)));
        if (added.count(name{"List","map"})) {
            expr g = var(mk_pi(name(),a,c));
            expr map = mk_app(mk_const(name{"List","map"},{u,v}),a,c,g);
            eq(mk_app(map,nil),mk_app(mk_const(name{"List","nil"},{v}),c));
            eq(mk_app(map,mk_app(cons,xs)),
               mk_app(mk_const(name{"List","cons"},{v}),c,mk_app(g,x),mk_app(map,xs)));
        }
        if (added.count(name{"List","foldl"})) {
            expr g = var(mk_pi(name(),c,mk_pi(name(),a,c))), init = var(c);
            expr fold = mk_app(mk_const(name{"List","foldl"},{v,u}),c,a,g);
            eq(mk_app(fold,init,nil),init);
            eq(mk_app(fold,init,mk_app(cons,xs)),mk_app(fold,mk_app(g,init,x),xs));
        }
    }
    if (added.count(name{"Nat","add"})) {
        expr i = var(nat_ty);
        eq(mk_app(mk_const(name{"Nat","add"}),i,zero),i);
    }
    if (added.count(name{"Nat","rec"})) {
        expr motive = var(mk_pi(name(),nat_ty,mk_sort(u)));
        expr base = var(mk_app(motive,zero)), i = var(nat_ty);
        expr step = var(mk_pi(name(),nat_ty,mk_pi(name(),mk_app(motive,mk_bvar(0)),
                          mk_app(motive,mk_app(succ,mk_bvar(1))))));
        expr rec = mk_app(mk_const(name{"Nat","rec"},{u}),motive,base,step);
        eq(mk_app(rec,zero),base);
        eq(mk_app(rec,mk_app(succ,i)),mk_app(step,i,mk_app(rec,i)));
    }
    if (added.count(name{"Bool","casesOn"})) {
        expr cases = mk_const(name{"Bool","casesOn"},{u});
        eq(mk_app(cases,m,f,l,r),l);
        eq(mk_app(cases,m,t,l,r),r);
    }
    if (added.count(name{"Bool","rec"})) {
        expr rec = mk_const(name{"Bool","rec"},{u});
        eq(mk_app(rec,m,l,r,f),l);
        eq(mk_app(rec,m,l,r,t),r);
    }
}

// `Nat.beq` decides conversion of closed naturals if it satisfies its defining
// equations in this environment: it then only returns true once both sides have
// unfolded to the same numeral. The case of two literals is a kernel primitive.
static bool decides_nat(environment const & env) {
    name beq_name{"Nat","beq"};
    auto d = env.find(beq_name);
    if (!d || !d->is_definition() || d->get_num_lparams()) return false;
    local_ctx ctx;
    name_generator gen;
    expr nat = mk_const(name("Nat")), beq = mk_const(beq_name), succ = mk_const(name{"Nat","succ"});
    expr m = ctx.mk_local_decl(gen,name(),nat), n = ctx.mk_local_decl(gen,name(),nat);
    expr zero = mk_lit(literal(::lean::nat(0))), no = mk_const(name{"Bool","false"});
    type_checker tc(env,ctx);
    auto eq = [&](expr const & a, expr const & b, expr const & v) {
        expr t = mk_app(beq,a,b);
        return is_constant(tc.whnf(tc.check(t)),name("Bool")) && tc.is_def_eq(t,v);
    };
    return eq(zero,mk_app(succ,n),no) && eq(mk_app(succ,m),zero,no) &&
        eq(mk_app(succ,m),mk_app(succ,n),mk_app(beq,m,n));
}

extern "C" lean_obj_res lean_imported_consts_find_entry_cached(
    b_lean_obj_arg cache, b_lean_obj_arg root, b_lean_obj_arg n);

class worker {
    std::mutex lock;
    int fd = -1;
    pid_t pid = -1;

    // Pin Environment.constants (field 0) and its immutable imported map₁
    // (ConstMap field 0). Parallel Elab.async branches share the exact same
    // map₁ pointer; only local declarations in map₂ can differ between them.
    // A default object_ref holds box(0), never a null pointer.
    object_ref constants;
    object_ref imported;
    std::atomic<object *> last{nullptr};
    static object * key(environment const & env) { return cnstr_get(env.raw(), 0); }
    static object * imported_map(environment const & env) { return cnstr_get(key(env), 0); }
    static bool is_in_imported(object * map1, name const & n, constant_info const & d) {
        object * res = lean_imported_consts_find_entry_cached(cnstr_get(map1, 0), map1, n.raw());
        if (is_scalar(res)) return false;
        object * pair = cnstr_get(res, 0);
        bool same = cnstr_get(pair, 0) == d.raw();
        dec(res);
        return same;
    }
    void remember(environment const & env) {
        auto map = key(env);
        if (map == constants.raw()) return;
        mark_mt(map);
        constants = object_ref(map, true);
        if (is_scalar(imported.raw())) {
            auto imp = imported_map(env);
            mark_mt(imp);
            imported = object_ref(imp, true);
        }
        last.store(map, std::memory_order_relaxed);
    }
    void stop() {
        last.store(nullptr, std::memory_order_relaxed);
        constants = object_ref();
        imported = object_ref();
        sent.clear(); audited.clear(); audited_local.clear();
        if (fd >= 0) close(fd);
        if (pid > 0) {
            pid_t state;
            do { state = waitpid(pid, nullptr, WNOHANG); } while (state < 0 && errno == EINTR);
            if (state == 0) {
                kill(pid, SIGKILL);
                while (waitpid(pid, nullptr, 0) < 0 && errno == EINTR) {}
            }
        }
        fd = -1;
        pid = -1;
    }
    bool start(char const * path, bool pair, bool trace) {
        if (auto sock = std::getenv("LEAN_SINTER_SOCKET"); sock && *sock) {
            using namespace std::chrono;
            auto start = steady_clock::now();
            fd = connect_worker(sock, path);
            if (fd >= 0) {
                if (trace) std::fprintf(stderr, "sinter: daemon connect_us=%lld\n",
                    (long long)duration_cast<microseconds>(steady_clock::now()-start).count());
                // Only a private worker has a pid that stop() may reap.
                return true;
            }
            if (trace) std::fprintf(stderr, "sinter: refusing decision socket, starting private worker\n");
        }
        int ends[2];
        if (socketpair(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0, ends)) return false;
        posix_spawn_file_actions_t act;
        bool init = posix_spawn_file_actions_init(&act) == 0;
        // Legacy workers use ! for a transport failure. A distinct command
        // prevents interpreting such failures as a negative conversion.
        char closed[] = "decide-worker", pairs[] = "decide-pair-worker";
        char * argv[] = {const_cast<char *>(path), pair ? pairs : closed, nullptr};
        pid_t child;
        bool ok = init && ends[0] > 2 && ends[1] > 2 &&
            !posix_spawn_file_actions_adddup2(&act, ends[1], STDIN_FILENO) &&
            !posix_spawn_file_actions_adddup2(&act, ends[1], STDOUT_FILENO) &&
            !posix_spawn(&child, path, &act, nullptr, argv, environ);
        if (init) posix_spawn_file_actions_destroy(&act);
        close(ends[1]);
        if (!ok) { close(ends[0]); return false; }
        fd = ends[0];
        pid = child;
        if (trace) std::fprintf(stderr, "sinter: worker spawn pid=%d\n", pid);
        return true;
    }
    declarations sent, audited, audited_local;
    std::vector<constant_info> blocked;
    bool refusedBefore(environment const & env, expr const & e) {
        if (blocked.empty()) return false;
        bool used = false;
        auto const & n = blocked.back().get_name();
        for_each(e,[&](expr const & t) {
            if (is_const(t,n) || (is_proj(t) && proj_sname(t) == n)) used = true;
            return !used;
        });
        if (!used) return false;
        for (auto const & d : blocked) {
            auto now = env.find(d.get_name());
            if (!now || now->raw() != d.raw()) return false;
        }
        return true;
    }
    bool exchange(std::string const & rq, char (&reply)[5]) {
        // There is exactly one outstanding request. Reject unsolicited data
        // both before sending and past the four bytes of the answer.
        char extra;
        if (recv(fd, &extra, 1, MSG_PEEK | MSG_DONTWAIT) != -1 || errno != EAGAIN)
            return false;
        using namespace std::chrono;
        auto until = steady_clock::now() + seconds(30);
        auto wait = [&](short events) {
            pollfd event{fd,events,0};
            auto left = duration_cast<milliseconds>(until - steady_clock::now()).count();
            return left > 0 && poll(&event,1,left) == 1 && (event.revents & events);
        };
        for (size_t i = 0; i < rq.size();) {
            if (!wait(POLLOUT)) return false;
            auto r = send(fd, rq.data()+i, rq.size()-i, MSG_NOSIGNAL | MSG_DONTWAIT);
            if (r <= 0) return false;
            i += r;
        }
        for (size_t i = 0; i < 4;) {
            if (!wait(POLLIN)) return false;
            auto r = recv(fd, reply + i, sizeof(reply) - i, MSG_DONTWAIT);
            if (r <= 0 || reply[0] != 'R') return false;
            i += r;
            if (i > 4) return false;
        }
        return true;
    }
public:
    ~worker() { stop(); }
    void advance(environment const & parent, environment const & child) {
        if (last.load(std::memory_order_relaxed) != key(parent)) return;
        // Missing a concurrent update only costs a revalidation on the next query.
        std::unique_lock<std::mutex> guard(lock, std::try_to_lock);
        if (guard && constants.raw() == key(parent)) remember(child);
    }
    void reset() {
        std::lock_guard<std::mutex> guard(lock);
        blocked.clear();
        stop();
    }
    static constexpr int busy = -2;
    int query(environment const & env, expr const & e, char const * path, bool trace,
              expr const * rhs, local_ctx const * ctx, b_obj_arg spines) {
        std::unique_lock<std::mutex> guard(lock, std::try_to_lock);
        if (!guard) return busy;
        using namespace std::chrono;
        auto startTime = steady_clock::now();
        // Siblings and unchecked changes have no ancestry guarantee.
        // When map₁ (imported .olean constants) is pointer-identical across
        // Elab.async branches, only local constants in audited_local need checks.
        if (constants.raw() != key(env)) {
            object * cur_imported = imported_map(env);
            if (imported.raw() == cur_imported) {
                for (auto const & [n, d] : audited_local) {
                    auto now = env.find(n);
                    if (!now || now->raw() != d.raw()) { stop(); break; }
                }
            } else {
                for (auto const & [n, d] : audited) {
                    auto now = env.find(n);
                    if (!now || now->raw() != d.raw()) { stop(); break; }
                }
                if (!audited.empty()) {
                    audited_local.clear();
                    for (auto const & [n, d] : audited) {
                        if (!is_in_imported(cur_imported, n, d)) audited_local.emplace(n, d);
                    }
                    mark_mt(cur_imported);
                    imported = object_ref(cur_imported, true);
                }
            }
            if (!audited.empty()) remember(env);
        }
        if (refusedBefore(env,e) || (rhs && refusedBefore(env,*rhs)))
            throw refused{blocked.front().get_name()};
        audit a(env,audited,ctx);
        a.check(e,rhs,spines);
        if (rhs) check_equations(env,a.added);
        // Switch only at a session boundary or monotonically as the
        // source closure grows. A compact request must never go to SSA.
        // Keep full telescopes for demand compilation. Large closures
        // containing a graph-only primitive still benefit from erasing
        // types here. Audit covers more edges than executable quotation,
        // so this is a conservative dispatch hint only.
        size_t closure_size = audited.size() + a.added.size();
        auto has = [&](name const & n) { return audited.count(n) || a.added.count(n); };
        bool compact = closure_size > 16384 || (closure_size > 2048 &&
            (has(name{"System","Platform","getNumBits"}) || has(name("panicCore")) ||
             has(name("panic")) || has(name("panicWithPos")) ||
             has(name("panicWithPosWithDecl")) || has(name("lcUnreachable"))));
        quotation q(env,sent,compact,rhs != nullptr);
        std::string rq;
        try {
            rq = q.encode(e,rhs);
        } catch (refused const &) {
            blocked = q.refusalPath();
            if (trace) {
                std::cerr << "sinter: dependency";
                for (auto it = blocked.rbegin(); it != blocked.rend(); ++it) std::cerr << " " << it->get_name();
                std::cerr << "\n";
            }
            throw;
        }
        auto encoded = steady_clock::now();
        if (trace) std::fprintf(stderr,"sinter: %ssend decls=%zu nodes=%u bytes=%zu quote_us=%lld audited=%zu\n",
            rhs ? "open " : "",q.added.size(),q.exprs.count,rq.size(),
            (long long)duration_cast<microseconds>(encoded-startTime).count(),a.added.size());
        if (fd < 0 && !start(path, rhs != nullptr, trace)) return -1;
        char reply[5];
        if (!exchange(rq,reply) || reply[0] != 'R' || reply[1] != '2' || reply[3] != '\n' ||
            (reply[2] != '?' && (rhs ? (reply[2] != '=' && reply[2] != '!') : (reply[2] != '0' && reply[2] != '1')))) {
            if (trace) std::fprintf(stderr, "sinter: worker refusal or malformed reply\n");
            stop();
            return -1;
        }
        // The mutex serializes I/O, but successive queries may come from
        // different Lean threads. Commit only after a complete response.
        for (auto const & [n,d] : q.added) { mark_mt(n.raw()); mark_mt(d.raw()); }
        sent.merge(q.added);
        object * cur_imported = imported_map(env);
        if (is_scalar(imported.raw())) {
            mark_mt(cur_imported);
            imported = object_ref(cur_imported, true);
        }
        for (auto const & [n,d] : a.added) {
            mark_mt(n.raw()); mark_mt(d.raw());
            if (!is_in_imported(imported.raw(), n, d)) audited_local.emplace(n, d);
        }
        audited.merge(a.added);
        remember(env);
        // R2? commits the declaration delta, but supplies no conversion.
        if (reply[2] == '?') {
            if (trace) std::fprintf(stderr, "sinter: worker declined query, retained table\n");
            return -1;
        }
        if (rhs) {
            bool equal = reply[2] == '=';
            if (trace) std::fprintf(stderr, "sinter: open %s worker_us=%lld\n", equal ? "equal" : "different",
                (long long)duration_cast<microseconds>(steady_clock::now()-encoded).count());
            return equal;
        }
        int answer = reply[2] - '0';
        if (trace) std::fprintf(stderr, "sinter: native worker_us=%lld bool=%d\n",
            (long long)duration_cast<microseconds>(steady_clock::now()-encoded).count(),answer);
        return answer;
    }
};

using sessions = std::array<worker, 8>;

static sessions & resident(bool open) {
    // An erased declaration must never satisfy an exact delta lookup.
    static sessions closed, pairs;
    return open ? pairs : closed;
}

// Per-constant positive/negative cache for Meta.Sinter.environment? over
// imported constants. Keyed by pinned (map₁, reducibilityExtra, flags) so
// parallel Elab.async branches share verified outcomes with shared_mutex
// reader concurrency, and cleared before any compacted region is unmapped.
class meta_env_cache {
    struct slot {
        object_ref map1;
        object_ref extra;
        uint8_t flags = 0;
        uint64_t stamp = 0;
        std::unordered_map<object *, uint8_t> status; // 1 = valid, 2 = invalid
    };
    static constexpr size_t max_slots = 4;
    static constexpr size_t max_entries = 65536;
    std::shared_mutex rwlock;
    std::array<slot, max_slots> slots;
    uint64_t clock = 0;
public:
    uint8_t check(b_obj_arg map1, b_obj_arg extra, uint8_t flags, b_obj_arg cinfo) {
        std::shared_lock<std::shared_mutex> guard(rwlock);
        for (auto const & s : slots) {
            if (s.map1.raw() == map1 && s.extra.raw() == extra && s.flags == flags) {
                auto it = s.status.find(cinfo);
                return it == s.status.end() ? 0 : it->second;
            }
        }
        return 0;
    }
    void record(b_obj_arg map1, b_obj_arg extra, uint8_t flags, b_obj_arg cinfos, uint8_t val) {
        size_t n = lean_array_size(cinfos);
        if (!n) return;
        std::unique_lock<std::shared_mutex> guard(rwlock);
        slot * target = nullptr;
        for (auto & s : slots) {
            if (s.map1.raw() == map1 && s.extra.raw() == extra && s.flags == flags) {
                target = &s;
                break;
            }
        }
        if (!target) {
            target = &slots[0];
            for (auto & s : slots) {
                if (is_scalar(s.map1.raw())) { target = &s; break; }
                if (s.stamp < target->stamp) target = &s;
            }
            mark_mt(map1);
            mark_mt(extra);
            target->map1 = object_ref(map1, true);
            target->extra = object_ref(extra, true);
            target->flags = flags;
            target->status.clear();
        }
        target->stamp = ++clock;
        for (size_t i = 0; i < n && target->status.size() < max_entries; ++i)
            target->status[lean_array_get_core(cinfos, i)] = val;
    }
    void clear() {
        std::unique_lock<std::shared_mutex> guard(rwlock);
        for (auto & s : slots) {
            s.map1 = object_ref();
            s.extra = object_ref();
            s.flags = 0;
            s.stamp = 0;
            s.status.clear();
        }
    }
};

static meta_env_cache & meta_env() {
    static meta_env_cache cache;
    return cache;
}
#endif

static uint8_t meta_env_check(b_obj_arg map1, b_obj_arg extra, uint8_t flags, b_obj_arg cinfo) {
#if defined(__linux__) && defined(__x86_64__)
    return meta_env().check(map1, extra, flags, cinfo);
#else
    (void)map1; (void)extra; (void)flags; (void)cinfo;
    return 0;
#endif
}

static void meta_env_record(b_obj_arg map1, b_obj_arg extra, uint8_t flags, b_obj_arg cinfos, uint8_t val) {
#if defined(__linux__) && defined(__x86_64__)
    meta_env().record(map1, extra, flags, cinfos, val);
#else
    (void)map1; (void)extra; (void)flags; (void)cinfos; (void)val;
#endif
}

void on_extension(environment const & parent, environment const & child) {
#if defined(__linux__) && defined(__x86_64__)
    for (bool open : {false, true})
        for (auto & w : resident(open)) w.advance(parent, child);
#endif
}

// Compacted objects are not kept alive by a constant_info reference.
// Drop all workers' environments and all local references before unmapping.
void before_region_free() {
#if defined(__linux__) && defined(__x86_64__)
    meta_env().clear();
    for (bool open : {false, true})
        for (auto & w : resident(open)) w.reset();
#endif
}

static int reduce(environment const & env, expr const & term, char const * path, bool trace,
                  expr const * rhs = nullptr, local_ctx const * ctx = nullptr,
                  b_obj_arg spines = nullptr) {
#if defined(__linux__) && defined(__x86_64__)
    try {
        // Prefer warm slots. Sequential clients start just one process per protocol.
        using namespace std::chrono;
        auto until = steady_clock::now() + seconds(2);
        for (;;) {
            for (auto & w : resident(rhs != nullptr)) {
                int answer = w.query(env,term,path,trace,rhs,ctx,spines);
                if (answer != worker::busy) return answer;
            }
            // Avoid a burst of large kernel reductions on saturation, but never
            // wait indefinitely: quotation may itself need a predecessor proof.
            if (steady_clock::now() >= until) return -1;
            poll(nullptr, 0, 2);
        }
    }
    catch (refused const & r) {
        if (trace) std::cerr << "sinter: rejected " << r.reason << "\n";
        return -1;
    }
    catch (unsupported const &) { return -1; }
#else
    return -1;
#endif
}
}
