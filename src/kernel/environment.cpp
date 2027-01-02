/*
Copyright (c) 2013-2014 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Leonardo de Moura
*/
#include <algorithm>
#include <atomic>
#include <chrono>
#include <condition_variable>
#include <cstdio>
#include <cstdlib>
#include <iterator>
#include <utility>
#include <vector>
#include <limits>
#include <mutex>
#include <unordered_map>
#include "runtime/flet.h"
#include "runtime/sstream.h"
#include "runtime/thread.h"
#include "runtime/sharecommon.h"
#include "util/io.h"
#include "kernel/environment.h"
#include "kernel/ptr_pair_set.h"
#include "kernel/kernel_exception.h"
#include "kernel/type_checker.h"
#include "kernel/instantiate.h"
#include "kernel/quot.h"

namespace lean {
namespace sinter { void on_extension(environment const &, environment const &); }
extern "C" object* lean_environment_add(object*, object*);
extern "C" object* lean_environment_find(object*, object*);
extern "C" object* lean_environment_mark_quot_init(object*);
extern "C" uint8 lean_environment_quot_init(object*);
extern "C" object* lean_kernel_record_unfold (object*, object*);
extern "C" object* lean_kernel_get_diag(object*);
extern "C" object* lean_kernel_set_diag(object*, object*);
extern "C" uint8 lean_kernel_diag_is_enabled(object*);

void diagnostics::record_unfold(name const & decl_name) {
    m_obj = lean_kernel_record_unfold(m_obj, decl_name.to_obj_arg());
}

scoped_diagnostics::scoped_diagnostics(environment const & env, bool collect) {
    if (collect) {
        diagnostics d(env.get_diag());
        if (lean_kernel_diag_is_enabled(d.to_obj_arg())) {
            m_diag = new diagnostics(d);
        } else
            m_diag = nullptr;
    } else {
        m_diag = nullptr;
    }
}

scoped_diagnostics::~scoped_diagnostics() {
    if (m_diag)
        delete m_diag;
}

environment scoped_diagnostics::update(environment const & env) const {
    if (m_diag)
        return env.set_diag(*m_diag);
    else
        return env;
}

diagnostics environment::get_diag() const {
    return diagnostics(lean_kernel_get_diag(to_obj_arg()));
}

environment environment::set_diag(diagnostics const & diag) const {
    return environment(lean_kernel_set_diag(to_obj_arg(), diag.to_obj_arg()));
}

bool environment::is_quot_initialized() const {
    return lean_environment_quot_init(to_obj_arg()) != 0;
}

void environment::mark_quot_initialized() {
    m_obj = lean_environment_mark_quot_init(m_obj);
}

optional<constant_info> environment::find(name const & n) const {
    return to_optional<constant_info>(lean_environment_find(to_obj_arg(), n.to_obj_arg()));
}

constant_info environment::get(name const & n) const {
    object * o = lean_environment_find(to_obj_arg(), n.to_obj_arg());
    if (is_scalar(o))
        throw unknown_constant_exception(*this, n);
    constant_info r(cnstr_get(o, 0), true);
    dec(o);
    return r;
}

static void check_no_metavar(environment const & env, name const & n, expr const & e) {
    if (has_metavar(e))
        throw declaration_has_metavars_exception(env, n, e);
}

static void check_no_fvar(environment const & env, name const & n, expr const & e) {
    if (has_fvar(e))
        throw declaration_has_free_vars_exception(env, n, e);
}

void check_no_metavar_no_fvar(environment const & env, name const & n, expr const & e) {
    check_no_metavar(env, n, e);
    check_no_fvar(env, n, e);
}

void check_no_loose_bvars (environment const & env, expr const & e) {
    if (has_loose_bvars(e))
        throw kernel_exception(env, "type checker does not support loose bound variables, replace them with free variables before invoking it");
}

static void check_name(environment const & env, name const & n) {
    if (env.find(n))
        throw already_declared_exception(env, n);
}

void environment::check_name(name const & n) const {
    ::lean::check_name(*this, n);
}

static void check_duplicated_univ_params(environment const & env, names ls) {
    while (!is_nil(ls)) {
        auto const & p = head(ls);
        ls = tail(ls);
        if (std::find(ls.begin(), ls.end(), p) != ls.end()) {
            throw kernel_exception(env, sstream() << "failed to add declaration to environment, "
                                   << "duplicate universe level parameter: '"
                                   << p << "'");
        }
    }
}

void environment::check_duplicated_univ_params(names ls) const {
    ::lean::check_duplicated_univ_params(*this, ls);
}

static void check_constant_val(environment const & env, constant_val const & v, type_checker & checker) {
    check_name(env, v.get_name());
    check_duplicated_univ_params(env, v.get_lparams());
    check_no_metavar_no_fvar(env, v.get_name(), v.get_type());
    expr sort = checker.check(v.get_type(), v.get_lparams());
    checker.ensure_sort(sort, v.get_type());
}

/* Closed caches of the environments most recently extended by `environment::add`. Elaboration and
   sequential replay add declarations to the latest extension, possibly from different threads.
   Other branches may define the same names differently, so a cache is only handed out for the very
   constant map that the previous checked addition returned. Holding on to the map rules out address
   reuse. An idle cache only retains terms of its own chain, and `clear` drops them all. */
class closed_cache_pool {
    struct chain {
        std::unique_ptr<closed_cache> cache;
        object_ref constants;
        bool quot;
    };
    static constexpr size_t max_idle = 4;
    std::mutex m_mutex;
    std::vector<chain> m_idle; // least recently used first

    static object * constants_of(environment const & env) { return cnstr_get(env.raw(), 0); }

    std::vector<chain>::iterator find(environment const & env) {
        bool quot = env.is_quot_initialized();
        return std::find_if(m_idle.begin(), m_idle.end(), [&](chain const & c) {
            return c.constants.raw() == constants_of(env) && c.quot == quot;
        });
    }

    static object_ref pin(environment const & env) {
        mark_mt(constants_of(env));
        return object_ref(constants_of(env), true);
    }
public:
    std::unique_ptr<closed_cache> take(environment const & env) {
        std::lock_guard<std::mutex> guard(m_mutex);
        auto it = find(env);
        bool hit = it != m_idle.end();
        if (!hit) {
            if (m_idle.size() < max_idle) return std::make_unique<closed_cache>(true);
            it = m_idle.begin();
        }
        auto cache = std::move(it->cache);
        m_idle.erase(it);
        // Still under the lock: another thread may be about to unmap what these terms refer to.
        if (!hit) cache->clear();
        return cache;
    }

    void give(std::unique_ptr<closed_cache> cache, environment const & env) {
        chain c{std::move(cache), pin(env), env.is_quot_initialized()};
        std::lock_guard<std::mutex> guard(m_mutex);
        if (m_idle.size() >= max_idle) m_idle.erase(m_idle.begin());
        m_idle.push_back(std::move(c));
    }

    void advance(environment const & parent, environment const & child) {
        std::lock_guard<std::mutex> guard(m_mutex);
        auto it = find(parent);
        if (it == m_idle.end()) return;
        it->constants = pin(child);
        it->quot = child.is_quot_initialized();
    }

    void clear() {
        std::lock_guard<std::mutex> guard(m_mutex);
        m_idle.clear();
    }
};

static closed_cache_pool & closed_caches() {
    // Never destroyed, since imported regions and the allocator may go first.
    static auto * pool = new closed_cache_pool;
    return *pool;
}

void clear_closed_caches() { closed_caches().clear(); }

// Diagnostics count every unfolding, including those that a cached result would skip.
static void reuse_closed(type_checker & checker, scoped_diagnostics const & diag, closed_cache * closed) {
    if (!diag.get()) checker.set_closed_cache(closed);
}

void environment::add_core(constant_info const & info) {
    m_obj = lean_environment_add(m_obj, info.to_obj_arg());
}

environment environment::add(constant_info const & info) const {
    return environment(lean_environment_add(to_obj_arg(), info.to_obj_arg()));
}

environment environment::add_axiom(declaration const & d, bool check, closed_cache * closed) const {
    scoped_diagnostics diag(*this, check);
    axiom_val const & v = d.to_axiom_val();
    if (check) {
        type_checker checker(*this, diag.get(), d.is_unsafe() ? definition_safety::unsafe : definition_safety::safe);
        reuse_closed(checker, diag, closed);
        check_constant_val(*this, v.to_constant_val(), checker);
    }
    return diag.update(add(constant_info(d)));
}

environment environment::add_definition(declaration const & d, bool check, closed_cache * closed) const {
    scoped_diagnostics diag(*this, check);
    definition_val const & v = d.to_definition_val();
    if (v.is_unsafe()) {
        /* Meta definition can be recursive.
           So, we check the header, add, and then type check the body. */
        if (check) {
            type_checker checker(*this, diag.get(), definition_safety::unsafe);
            check_constant_val(*this, v.to_constant_val(), checker);
        }
        environment new_env = add(constant_info(d));
        if (check) {
            type_checker checker(new_env, diag.get(), definition_safety::unsafe);
            check_no_metavar_no_fvar(new_env, v.get_name(), v.get_value());
            expr val_type = checker.check(v.get_value(), v.get_lparams());
            if (!checker.is_def_eq(val_type, v.get_type()))
                throw definition_type_mismatch_exception(new_env, d, val_type);
        }
        return diag.update(new_env);
    } else {
        if (check) {
            type_checker checker(*this, diag.get());
            reuse_closed(checker, diag, closed);
            check_constant_val(*this, v.to_constant_val(), checker);
            check_no_metavar_no_fvar(*this, v.get_name(), v.get_value());
            expr val_type = checker.check(v.get_value(), v.get_lparams());
            if (!checker.is_def_eq(val_type, v.get_type()))
                throw definition_type_mismatch_exception(*this, d, val_type);
        }
        return diag.update(add(constant_info(d)));
    }
}

static void check_theorem_header(environment const & env, theorem_val const & v, expr const & type,
                                 type_checker & checker) {
    check_constant_val(env, v.to_constant_val(), checker);
    if (!checker.is_prop(type))
        throw theorem_type_is_not_prop(env, v.get_name(), type);
}

static void check_body(environment const & env, declaration const & d, constant_val const & v,
                       expr const & val, expr const & type, type_checker & checker) {
    check_no_metavar_no_fvar(env, v.get_name(), val);
    expr val_type = checker.check(val, v.get_lparams());
    if (!checker.is_def_eq(val_type, type))
        throw definition_type_mismatch_exception(env, d, val_type);
}

/* Hash-cons the type and value of a theorem. The compactor has already done so for terms of an
   imported region. The tables are gone before checking starts: they assume that the copies stay
   private to one thread, while a shared closed cache publishes some of them. */
static std::pair<expr, expr> share_theorem(theorem_val const & v) {
    if (lean_is_persistent(v.get_type().raw()) && lean_is_persistent(v.get_value().raw()))
        return {v.get_type(), v.get_value()};
    sharecommon_persistent_fn share;
    expr val(share(v.get_value().raw()));
    expr type(share(v.get_type().raw()));
    return {type, val};
}

environment environment::add_theorem(declaration const & d, bool check, closed_cache * closed) const {
    scoped_diagnostics diag(*this, check);
    theorem_val const & v = d.to_theorem_val();
    if (check) {
        auto [type, val] = share_theorem(v);
        type_checker checker(*this, diag.get());
        reuse_closed(checker, diag, closed);
        check_theorem_header(*this, v, type, checker);
        check_body(*this, d, v.to_constant_val(), val, type, checker);
    }
    return diag.update(add(constant_info(d)));
}

environment environment::add_opaque(declaration const & d, bool check, closed_cache * closed) const {
    scoped_diagnostics diag(*this, check);
    opaque_val const & v = d.to_opaque_val();
    if (check) {
        type_checker checker(*this, diag.get());
        reuse_closed(checker, diag, closed);
        check_constant_val(*this, v.to_constant_val(), checker);
        check_body(*this, d, v.to_constant_val(), v.get_value(), v.get_type(), checker);
    }
    return diag.update(add(constant_info(d)));
}

// constant_info(declaration) preserves the wrapper's identity. Readers can only
// depend on earlier tasks, never themselves. Do not hold this lock while waiting.
static std::mutex g_proof_mutex;
static std::unordered_map<object *, object_ref> g_proofs;

extern "C" LEAN_EXPORT object * lean_replay_watch(b_obj_arg decl, b_obj_arg task) {
    if (obj_tag(decl) == static_cast<unsigned>(declaration_kind::Theorem)) {
        std::lock_guard<std::mutex> guard(g_proof_mutex);
        g_proofs.emplace(decl, object_ref(task, true));
    }
    return box(0);
}

extern "C" LEAN_EXPORT object * lean_replay_retire(b_obj_arg decl) {
    if (obj_tag(decl) == static_cast<unsigned>(declaration_kind::Theorem)) {
        std::lock_guard<std::mutex> guard(g_proof_mutex);
        g_proofs.erase(decl);
    }
    return box(0);
}

void wait_for_replay_proof(constant_info const & info) {
    object_ref task;
    {
        std::lock_guard<std::mutex> guard(g_proof_mutex);
        auto it = g_proofs.find(info.raw());
        if (it == g_proofs.end()) return;
        task = it->second;
    }
    if (obj_tag(lean_task_get(task.raw())) == 0)
        throw exception("cannot unfold a rejected proof during replay");
}

// Theorems can be unfolded by the kernel. Replay fences actual value
// instantiation while allowing signature lookups to proceed.
environment environment::add_replay_header(declaration const & d) const {
    type_checker checker(*this);
    if (d.is_theorem()) {
        auto const & v = d.to_theorem_val();
        check_theorem_header(*this, v, v.get_type(), checker);
    } else if (d.is_opaque() && !d.is_unsafe()) {
        check_constant_val(*this, d.to_opaque_val().to_constant_val(), checker);
    } else {
        throw kernel_exception(*this, "invalid declaration for parallel replay");
    }
    environment result = add(constant_info(d));
    sinter::on_extension(*this, result);
    return result;
}

void environment::check_replay_body(declaration const & d) const {
    type_checker checker(*this);
    if (d.is_theorem()) {
        auto const & v = d.to_theorem_val();
        auto [type, val] = share_theorem(v);
        check_body(*this, d, v.to_constant_val(), val, type, checker);
    } else if (d.is_opaque() && !d.is_unsafe()) {
        auto const & v = d.to_opaque_val();
        check_body(*this, d, v.to_constant_val(), v.get_value(), v.get_type(), checker);
    } else {
        throw kernel_exception(*this, "invalid declaration for parallel replay");
    }
}

extern "C" LEAN_EXPORT object * lean_replay_add_header(b_obj_arg env, b_obj_arg decl) {
    scope_max_heartbeat s(0);
    scope_max_rec_depth s2(0);
    scope_cancel_tk s3(nullptr);
    return catch_kernel_exceptions<object_ref>([&]() {
        declaration d(decl, true);
        // Even concurrent replays of the same input need distinct keys.
        if (d.is_theorem())
            d = declaration(mk_cnstr(obj_tag(decl), d.to_theorem_val()));
        environment result = environment(env, true).add_replay_header(d);
        return mk_cnstr(0, result, d);
    });
}

extern "C" LEAN_EXPORT object * lean_replay_check_body(b_obj_arg env, b_obj_arg decl) {
    scope_max_heartbeat s(0);
    scope_max_rec_depth s2(0);
    scope_cancel_tk s3(nullptr);
    return catch_kernel_exceptions<object_ref>([&]() {
        environment(env, true).check_replay_body(declaration(decl, true));
        return object_ref();
    });
}

environment environment::add_mutual(declaration const & d, bool check) const {
    scoped_diagnostics diag(*this, check);
    definition_vals const & vs = d.to_definition_vals();
    if (empty(vs))
        throw kernel_exception(*this, "invalid empty mutual definition");
    definition_safety safety = head(vs).get_safety();
    if (safety == definition_safety::safe)
        throw kernel_exception(*this, "invalid mutual definition, declaration is not tagged as unsafe/partial");
    names const & lparams = head(vs).get_lparams();
    /* Check declarations header */
    if (check) {
        type_checker checker(*this, diag.get(), safety);
        name_set found;
        for (definition_val const & v : vs) {
            if (v.get_safety() != safety)
                throw kernel_exception(*this, "invalid mutual definition, declarations must have the same safety annotation");
            if (v.get_lparams() != lparams)
                throw kernel_exception(*this, "invalid mutual definition, declarations must have the same universe level parameters");
            /* The `check_name` in `check_constant_val` only sees `*this`, where none of the block's
               own names have been declared yet, so duplicates within the block need their own check.
               Otherwise every member but the last would be added and then overwritten. */
            if (found.contains(v.get_name()))
                throw kernel_exception(*this, sstream() << "invalid mutual definition, duplicate declaration name '"
                                       << v.get_name() << "'");
            found.insert(v.get_name());
            check_constant_val(*this, v.to_constant_val(), checker);
        }
    }
    /* Add declarations */
    environment new_env = *this;
    for (definition_val const & v : vs) {
        new_env.add_core(constant_info(v));
    }
    /* Check actual definitions */
    if (check) {
        type_checker checker(new_env, diag.get(), safety);
        for (definition_val const & v : vs) {
            check_no_metavar_no_fvar(new_env, v.get_name(), v.get_value());
            expr val_type = checker.check(v.get_value(), v.get_lparams());
            if (!checker.is_def_eq(val_type, v.get_type()))
                throw definition_type_mismatch_exception(new_env, d, val_type);
        }
    }
    return diag.update(new_env);
}

environment environment::add(declaration const & d, bool check) const {
    auto add_with = [&](closed_cache * closed) {
        switch (d.kind()) {
        case declaration_kind::Axiom:            return add_axiom(d, check, closed);
        case declaration_kind::Definition:       return add_definition(d, check, closed);
        case declaration_kind::Theorem:          return add_theorem(d, check, closed);
        case declaration_kind::Opaque:           return add_opaque(d, check, closed);
        case declaration_kind::MutualDefinition: return add_mutual(d, check);
        case declaration_kind::Quot:             return add_quot();
        case declaration_kind::Inductive:        return add_inductive(d);
        }
        lean_unreachable();
    };
    bool single = d.is_axiom() || d.is_definition() || d.is_theorem() || d.is_opaque();
    if (check && single && !d.is_unsafe()) {
        // A rejected declaration takes its cache down with it.
        auto cache = closed_caches().take(*this);
        environment result = add_with(cache.get());
        closed_caches().give(std::move(cache), result);
        return result;
    }
    environment result = add_with(nullptr);
    // All of these only introduce new names. Unchecked additions do not guarantee that.
    if (check) closed_caches().advance(*this, result);
    return result;
}
/*
addDeclCore (env : Environment) (maxHeartbeats : USize) (maxRecDepth : USize) (decl : @& Declaration)
  (cancelTk? : @& Option IO.CancelToken) : Except Kernel.Exception Environment
*/
extern "C" LEAN_EXPORT object * lean_add_decl(object * env, size_t max_heartbeat, size_t max_rec_depth,
    object * decl, object * opt_cancel_tk) {
    scope_max_heartbeat s(max_heartbeat);
    scope_max_rec_depth s2(max_rec_depth);
    scope_cancel_tk s3(is_scalar(opt_cancel_tk) ? nullptr : cnstr_get(opt_cancel_tk, 0));
    return catch_kernel_exceptions<environment>([&]() {
            environment parent(env);
            environment result = parent.add(declaration(decl, true));
            // Only checked additions guarantee that existing names are preserved.
            sinter::on_extension(parent, result);
            return result;
        });
}

extern "C" LEAN_EXPORT object * lean_add_decl_without_checking(object * env, object * decl) {
    return catch_kernel_exceptions<environment>([&]() {
            return environment(env).add(declaration(decl, true), false);
        });
}

#ifdef LEAN_MULTI_THREAD
namespace {
// A failed fast path requests ordinary, deterministic replay. Never propagate
// exceptions across the C ABI, or leave readers of a compacted region behind.
struct retry_replay {};
static void require_replay(bool ok) { if (!ok) throw retry_replay{}; }

template<class F>
void replay_workers(size_t count, F const & f) {
    std::atomic<bool> failed{false};
    std::vector<std::unique_ptr<lthread>> workers;
    workers.reserve(count);
    auto run = [&](size_t i) {
        try {
            scope_max_heartbeat hb(0);
            scope_max_rec_depth depth(0);
            scope_cancel_tk tk(nullptr);
            f(i);
        } catch (...) {
            failed = true;
        }
    };
    try {
        for (size_t i = 1; i < count; ++i)
            workers.emplace_back(new lthread([&, i] { run(i); }));
    } catch (...) {
        failed = true;
    }
    // Even on partial startup, a waiting worker needs its publisher.
    if (!workers.empty() || !failed) run(0);
    for (auto & w : workers) w->join();
    require_replay(!failed);
}

using index_t = uint32_t;
constexpr index_t absent = UINT32_MAX;
using indices = std::vector<index_t>;
using constants = std::vector<constant_info>;

// Walk ImportedTree and its single-module ConstTrie subtrees. Forcing the
// merged nodes preserves finalizeImport's choice among duplicate entries.
static void collect_constants(object * t, bool imported, constants & out) {
    auto tag = obj_tag(t);
    if (imported && tag == 0)
        return collect_constants(cnstr_get(t, 1), false, out);
    object * entry = cnstr_get(t, 1);
    if (imported)
        entry = is_scalar(entry) ? nullptr : cnstr_get(cnstr_get(entry, 0), 0);
    else if (tag == 1)
        entry = nullptr;
    if (entry) {
        constant_info ci(entry, true);
        require_replay(name::eq(cnstr_get(t, 0), ci.get_name().raw()));
        if (!ci.is_unsafe() && !(ci.is_definition() &&
                ci.to_definition_val().get_safety() == definition_safety::partial))
            out.emplace_back(std::move(ci));
    }
    if (!imported && tag == 0) return;
    object * cs = cnstr_get(t, imported || tag == 2 ? 2 : 1);
    if (imported && tag == 2) cs = lean_thunk_get(cs);
    for (size_t i = 0; i < lean_array_size(cs); ++i)
        collect_constants(lean_array_cptr(cs)[i], imported, out);
}

class replay_graph {
    struct slot { object * key = nullptr; index_t idx; };
    std::vector<slot> table;
    indices owner;
    std::vector<size_t> offsets;
    indices children;

    size_t bucket(name const & n) const {
        size_t i = n.hash() & (table.size() - 1);
        while (table[i].key && !name::eq(table[i].key, n.raw()))
            i = (i + 1) & (table.size() - 1);
        return i;
    }

    index_t lookup(name const & n) const {
        auto const & s = table[bucket(n)];
        return s.key ? s.idx : absent;
    }

    index_t inductive(name const & n) const {
        auto i = lookup(n);
        require_replay(i != absent && decls[i].is_inductive());
        return i;
    }

    // All outputs of a mutual block become available at the same time.
    index_t producer(index_t i) const {
        auto const & ci = decls[i];
        if (ci.is_quot()) {
            auto q = lookup("Quot");
            require_replay(q != absent && decls[q].is_quot() && quot_is_decl(ci.get_name()));
            return q;
        }
        if (ci.is_constructor()) {
            i = inductive(ci.to_constructor_val().get_induct());
        } else if (ci.is_recursor()) {
            auto const & all = ci.to_recursor_val().get_all();
            require_replay(!empty(all));
            i = inductive(head(all));
        }
        if (!decls[i].is_inductive()) return i;
        auto const & all = decls[i].to_inductive_val().get_all();
        require_replay(!empty(all) && std::find(all.begin(), all.end(), decls[i].get_name()) != all.end());
        auto root = inductive(head(all));
        require_replay(decls[root].to_inductive_val().get_all() == all);
        return root;
    }

    // Reuse the common case of for_each's visited set across declarations.
    // Collisions use a full set, so even highly shared terms take linear work.
    struct scanner {
        struct visit { object * ptr; index_t decl = absent; };
        visit hot[4096];
        size_t nodes = 0;
        indices seen;
        indices deps;
        explicit scanner(size_t n) : seen(n, absent) {}

        template<class F>
        void walk(expr const & e, index_t i, ptr_pair_set & overflow, F const & use) {
            if (is_const(e)) return use(const_name(e));
            if (e.kind() <= expr_kind::Sort) return;
            auto & v = hot[(reinterpret_cast<uintptr_t>(e.raw()) >> 3) % std::size(hot)];
            if (v.decl == i) {
                if (v.ptr == e.raw() || !overflow.insert(e.raw(), 0)) return;
            } else {
                v = {e.raw(), i};
            }
            ++nodes;
            auto visit = [&](expr const & part) { walk(part, i, overflow, use); };
            switch (e.kind()) {
            case expr_kind::App: visit(app_fn(e)); visit(app_arg(e)); break;
            case expr_kind::Lambda: case expr_kind::Pi:
                visit(binding_domain(e)); visit(binding_body(e)); break;
            case expr_kind::Let: visit(let_type(e)); visit(let_value(e)); visit(let_body(e)); break;
            case expr_kind::MData: visit(mdata_expr(e)); break;
            case expr_kind::Proj: use(proj_sname(e)); visit(proj_expr(e)); break;
            case expr_kind::Lit:
                if (is_string_lit(e)) {
                    use(name{"String", "ofList"});
                    use(name{"Char", "ofNat"});
                }
                break;
            default: throw retry_replay{};
            }
        }
    };

    void scan(index_t i, scanner & s) const {
        auto const & ci = decls[i];
        s.deps.clear();
        s.nodes = 1;
        auto use = [&](name const & n) {
            auto j = lookup(n);
            if (j == absent) return;
            j = owner[j];
            if (s.seen[j] == i || (j == owner[i] && ci.is_constructor())) return;
            s.seen[j] = i;
            s.deps.push_back(j);
        };
        if (ci.is_quot()) {
            if (owner[i] == i) use("Eq");
            return;
        }
        if (ci.is_recursor()) return; // generated by the kernel
        ptr_pair_set overflow;
        s.walk(ci.get_type(), i, overflow, use);
        if (ci.has_value(true)) s.walk(ci.get_value(true), i, overflow, use);
    }

public:
    constants decls;
    indices pending, generated, ready;
    size_t nodes = 0;
    // Distinct subterms of a declaration, and of the longest chain of dependents starting with it.
    std::vector<uint64_t> cost, chain;

    void extract(object * tree, size_t threads) {
        // This covers all reachable types and values. Forcing a shared thunk
        // also marks its result before publishing it to other threads.
        mark_mt(tree);
        if (obj_tag(tree) == 0 || !is_scalar(cnstr_get(tree, 1))) {
            collect_constants(tree, true, decls);
        } else {
            object * cs = cnstr_get(tree, 2);
            if (obj_tag(tree) == 2) cs = lean_thunk_get(cs);
            std::atomic<size_t> next{0};
            std::vector<constants> parts(threads);
            replay_workers(threads, [&](size_t t) {
                for (;;) {
                    size_t i = next.fetch_add(1, std::memory_order_relaxed);
                    if (i >= lean_array_size(cs)) break;
                    collect_constants(lean_array_cptr(cs)[i], true, parts[t]);
                }
            });
            size_t size = 0;
            for (auto & part : parts) size += part.size();
            decls.reserve(size);
            for (auto & part : parts) std::move(part.begin(), part.end(), std::back_inserter(decls));
        }
        require_replay(decls.size() < absent && decls.size() <= std::numeric_limits<size_t>::max() / 4);
        owner.reserve(decls.size());
        size_t cap = 1;
        while (cap < 2 * decls.size()) cap *= 2;
        table.resize(cap);
        for (index_t i = 0; i < decls.size(); ++i) {
            auto const & n = decls[i].get_name();
            auto & s = table[bucket(n)];
            require_replay(!s.key);
            s = {n.raw(), i};
        }
        for (index_t i = 0; i < decls.size(); ++i) {
            owner.push_back(producer(i));
            if (decls[i].is_constructor() || decls[i].is_recursor()) generated.push_back(i);
        }
    }

    template<class F>
    void successors(index_t i, F const & f) const {
        for (size_t j = offsets[i]; j < offsets[i+1]; ++j)
            f(children[j]);
    }

    void build(size_t threads) {
        size_t n = decls.size();
        struct edge { index_t from, to; };
        std::vector<std::vector<edge>> parts(threads);
        cost.resize(n);
        std::atomic<size_t> next{0};
        replay_workers(threads, [&](size_t t) {
            scanner s(n);
            for (;;) {
                size_t start = next.fetch_add(32, std::memory_order_relaxed);
                if (start >= n) break;
                for (size_t i = start; i < std::min(n, start + 32); ++i) {
                    scan(i, s);
                    cost[i] = s.nodes;
                    for (auto j : s.deps) parts[t].push_back({j, owner[i]});
                }
            }
        });
        // Reverse the edges into compressed sparse rows for the ready queue.
        pending.resize(n);
        offsets.resize(n + 1);
        for (auto & part : parts) {
            for (auto e : part) {
                ++offsets[e.from+1];
                require_replay(++pending[e.to] != 0);
            }
        }
        for (size_t i = 0; i < n; ++i) {
            offsets[i+1] += offsets[i];
            if (owner[i] == i) {
                ++nodes;
                if (!pending[i]) ready.push_back(i);
            }
        }
        auto pos = offsets;
        children.resize(offsets.back());
        for (auto & part : parts)
            for (auto e : part) children[pos[e.from]++] = e.to;

        // Reject cycles before evaluating anything. During verification we
        // release each successor as soon as its own last predecessor passes.
        auto counts = pending;
        auto order = ready;
        for (size_t i = 0; i < order.size(); ++i)
            successors(order[i], [&](index_t j) { if (!--counts[j]) order.push_back(j); });
        require_replay(order.size() == nodes);
        chain = cost;
        for (size_t k = order.size(); k-- > 0;) {
            auto i = order[k];
            uint64_t rest = 0;
            successors(i, [&](index_t j) { rest = std::max(rest, chain[j]); });
            chain[i] += rest;
        }
    }

    declaration block(index_t i) const {
        auto const & ci = decls[i];
        if (ci.is_quot()) return declaration(box(static_cast<unsigned>(declaration_kind::Quot)));
        auto const & v = ci.to_inductive_val();
        auto const & params = static_cast<nat const &>(cnstr_get_ref(v, 1));
        require_replay(params.is_small());
        buffer<inductive_type> types;
        for (auto const & n : v.get_all()) {
            auto const & type = decls[inductive(n)];
            auto const & ind = type.to_inductive_val();
            require_replay(ind.get_all() == v.get_all() && type.get_lparams() == ci.get_lparams() &&
                           static_cast<nat const &>(cnstr_get_ref(ind, 1)) == params);
            buffer<constructor> ctors;
            for (auto const & c : ind.get_cnstrs()) {
                auto j = lookup(c);
                require_replay(j != absent && decls[j].is_constructor() &&
                               decls[j].to_constructor_val().get_induct() == n);
                ctors.push_back(constructor(c, decls[j].get_type()));
            }
            types.push_back(inductive_type(n, type.get_type(), constructors(ctors)));
        }
        return mk_inductive_decl(ci.get_lparams(), params, inductive_types(types), false);
    }

    void check_generated(environment const & env, object * same, size_t threads) const {
        std::atomic<size_t> next{0};
        replay_workers(threads, [&](size_t) {
            for (;;) {
                size_t p = next.fetch_add(1, std::memory_order_relaxed);
                if (p >= generated.size()) return;
                auto const & expected = decls[generated[p]];
                auto actual = env.get(expected.get_name());
                inc(same);
                require_replay(unbox(lean_apply_2(same, actual.to_obj_arg(), expected.to_obj_arg())));
            }
        });
    }
};

// The theorem and definition cases use the same checker for the header and
// body. Imported expressions are already shared by the olean compactor.
static void verify_constant(environment const & env, constant_info const & ci, closed_cache & closed) {
    // declaration.h already asserts matching tags for definitions, theorems and axioms.
    static_assert(static_cast<unsigned>(declaration_kind::Opaque) == static_cast<unsigned>(constant_info_kind::Opaque));
    declaration d(ci.raw(), true);
    type_checker checker(env);
    checker.set_closed_cache(&closed);
    if (ci.is_definition()) {
        auto const & v = ci.to_definition_val();
        check_constant_val(env, v.to_constant_val(), checker);
        check_body(env, d, v.to_constant_val(), v.get_value(), v.get_type(), checker);
    } else if (ci.is_theorem()) {
        auto const & v = ci.to_theorem_val();
        check_theorem_header(env, v, v.get_type(), checker);
        check_body(env, d, v.to_constant_val(), v.get_value(), v.get_type(), checker);
    } else if (ci.is_opaque()) {
        auto const & v = ci.to_opaque_val();
        check_constant_val(env, v.to_constant_val(), checker);
        check_body(env, d, v.to_constant_val(), v.get_value(), v.get_type(), checker);
    } else {
        require_replay(ci.is_axiom());
        check_constant_val(env, ci.to_axiom_val().to_constant_val(), checker);
    }
}

// One publisher owns all environment updates. Each worker checks complete
// declarations against the immutable prefix it took from the queue. In particular
// neither a definition nor a reducible proof can be read before its body passes.
class replay_scheduler {
    // Workers take several small declarations at once while there are plenty for everybody.
    static constexpr size_t max_batch = 16;
    static constexpr uint64_t max_batch_cost = 1024;

    replay_graph & graph;
    size_t workers = 1;
    std::mutex lock;
    std::condition_variable work, result;
    bool stopped = false;
    std::atomic<size_t> waiting{0};
    indices completed, structural;
    indices queue; // heap: start the longest remaining chain first
    environment published;

    bool later(index_t i, index_t j) const { return graph.chain[i] < graph.chain[j]; }

    void enqueue(index_t i) {
        auto const & ci = graph.decls[i];
        if (ci.is_inductive() || ci.is_quot()) {
            structural.push_back(i);
        } else {
            queue.push_back(i);
            std::push_heap(queue.begin(), queue.end(), [&](index_t a, index_t b) { return later(a, b); });
        }
    }

    index_t dequeue() {
        std::pop_heap(queue.begin(), queue.end(), [&](index_t a, index_t b) { return later(a, b); });
        auto i = queue.back();
        queue.pop_back();
        return i;
    }

    void stop() {
        std::lock_guard<std::mutex> guard(lock);
        stopped = true;
        work.notify_all();
        result.notify_one();
    }

    void worker() {
        // All snapshots belong to the single chain of environments that the publisher extends.
        closed_cache closed(false);
        scope_lparams_cache lparams(8192);
        indices batch, done;
        std::unique_lock<std::mutex> guard(lock);
        auto report = [&] {
            completed.insert(completed.end(), done.begin(), done.end());
            done.clear();
            result.notify_one();
        };
        for (;;) {
            if (!stopped && queue.empty()) {
                ++waiting;
                work.wait(guard, [&] { return stopped || !queue.empty(); });
                --waiting;
            }
            if (stopped) return;
            size_t limit = std::min(max_batch, queue.size() / (2 * workers));
            uint64_t cost = 0;
            batch.clear();
            do {
                batch.push_back(dequeue());
                cost += graph.cost[batch.back()];
            } while (batch.size() < limit && cost < max_batch_cost);
            environment pre = published;
            guard.unlock();
            for (auto i : batch) {
                // Do not sit on results that could give an idle worker something to do.
                if (!done.empty() && waiting.load(std::memory_order_relaxed)) {
                    guard.lock();
                    report();
                    guard.unlock();
                }
                verify_constant(pre, graph.decls[i], closed);
                done.push_back(i);
            }
            guard.lock();
            report();
        }
    }

    void publish() {
        size_t remaining = graph.nodes;
        indices batch, next;
        while (remaining) {
            {
                std::unique_lock<std::mutex> guard(lock);
                result.wait(guard, [&] { return stopped || !completed.empty() || !structural.empty(); });
                require_replay(!stopped);
                batch.clear();
                batch.swap(completed);
            }
            environment env = published;
            for (auto i : batch) {
                auto const & ci = graph.decls[i];
                // A block may have introduced a generated name since dispatch.
                check_name(env, ci.get_name());
                env = environment(lean_environment_add(env.steal(), ci.to_obj_arg()));
            }
            if (!structural.empty()) {
                auto i = structural.back();
                structural.pop_back();
                env = env.add(graph.block(i));
                batch.push_back(i);
            }
            mark_mt(env.raw());
            remaining -= batch.size();
            next.clear();
            for (auto i : batch)
                graph.successors(i, [&](index_t j) { if (!--graph.pending[j]) next.push_back(j); });
            std::lock_guard<std::mutex> guard(lock);
            std::swap(published, env);
            for (auto i : next) enqueue(i);
            if (size_t idle = waiting) {
                if (queue.size() >= idle) work.notify_all();
                else for (size_t i = 0; i < queue.size(); ++i) work.notify_one();
            }
        }
    }

public:
    replay_scheduler(replay_graph & g, environment const & env) : graph(g), published(env) {
        mark_mt(published.raw());
        for (auto i : graph.ready) enqueue(i);
    }

    environment check(size_t threads) {
        workers = threads;
        replay_workers(threads + 1, [&](size_t t) {
            try {
                if (t) worker();
                else { publish(); stop(); }
            } catch (...) {
                stop();
                throw;
            }
        });
        return published;
    }
};
}
#endif

extern "C" LEAN_EXPORT uint8 lean_replay_constants_parallel(b_obj_arg env, b_obj_arg tree,
                                                           b_obj_arg same, size_t threads) {
#ifdef LEAN_MULTI_THREAD
    try {
        require_replay(threads > 1 && threads <= 64);
        mark_mt(same);
        replay_graph g;
        auto stamp = std::chrono::steady_clock::now();
        auto trace = [&](char const * stage) {
            auto now = std::chrono::steady_clock::now();
            if (std::getenv("LEAN_REPLAY_TRACE"))
                std::fprintf(stderr, "replay %s n=%zu %.3fs\n", stage, g.decls.size(),
                    std::chrono::duration<double>(now-stamp).count());
            stamp = now;
        };
        g.extract(tree, threads);
        trace("extract");
        g.build(threads);
        trace("graph");
        auto checked = replay_scheduler(g, environment(env, true)).check(threads);
        trace("check");
        g.check_generated(checked, same, threads);
        trace("generated");
        return 1;
    } catch (...) {
        if (std::getenv("LEAN_REPLAY_TRACE")) std::fprintf(stderr, "replay retry\n");
    }
#endif
    return 0;
}

void initialize_environment() {
}

void finalize_environment() {
}
}
