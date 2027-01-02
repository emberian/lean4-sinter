/*
Copyright (c) 2013 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Leonardo de Moura
*/
#include <algorithm>
#include <limits>
#include <memory>
#include "kernel/replace_fn.h"
#include "kernel/declaration.h"
#include "kernel/kernel_exception.h"
#include "kernel/instantiate.h"

namespace lean {
// Both the kernel's expr buffer and Lean's array can be indexed without copying.
static expr const & subst_at(expr const * subst, size_t i) { return subst[i]; }
static expr const & subst_at(object * const * subst, size_t i) { return TO_REF(expr, subst[i]); }

template<bool Rev, typename T>
static expr instantiate_core(expr const & a, size_t start, size_t n, T const * subst) {
    if (start >= get_loose_bvar_range(a) || n == 0)
        return a;
    unsigned s = static_cast<unsigned>(start);
    auto replace_var = [=](expr const & m, unsigned offset) -> expr {
        // A bvar's cached range is exactly its index plus one. The skip predicate
        // ensures that the index is at least s + offset and fits in 20 bits.
        unsigned idx = get_loose_bvar_range(m) - 1;
        size_t i = idx - s - offset;
        if (i >= n)
            return mk_bvar(idx - n);
        expr const & v = subst_at(subst, Rev ? n - 1 - i : i);
        return lift_loose_bvars(v, offset);
    };
    if (is_bvar(a))
        return replace_var(a, 0);
    return replace_tpl(a, [=](expr const & m, unsigned offset) -> optional<expr> {
            if (is_bvar(m))
                return some_expr(replace_var(m, offset));
            return none_expr();
        }, true, [=](expr const & m, unsigned offset) -> expr const * {
            auto range = get_loose_bvar_range(m);
            if (s + offset >= range) return &m;
            // A substitution already in scope is its own memoized result.
            if (is_bvar(m)) {
                size_t i = range - 1 - s - offset;
                if (i < n) {
                    expr const & v = subst_at(subst, Rev ? n - 1 - i : i);
                    if (!offset || !has_loose_bvars(v)) return &v;
                }
            }
            return nullptr;
        });
}

expr instantiate(expr const & a, size_t start, size_t n, expr const * subst) {
    return instantiate_core<false>(a, start, n, subst);
}

expr instantiate(expr const & e, size_t n, expr const * s) { return instantiate(e, 0, n, s); }
expr instantiate(expr const & e, size_t i, expr const & s) { return instantiate(e, i, 1, &s); }
expr instantiate(expr const & e, expr const & s) { return instantiate(e, 0, s); }

extern "C" LEAN_EXPORT object * lean_expr_instantiate1(object * a0, object * e0) {
    return instantiate_core<false>(TO_REF(expr, a0), 0, 1, &e0).steal();
}

expr instantiate_borrowed(expr const & e, size_t n, object * const * s) {
    return instantiate_core<false>(e, 0, n, s);
}

static object * lean_expr_instantiate_core(b_obj_arg a0, size_t n, object ** subst) {
    return instantiate_core<false>(TO_REF(expr, a0), 0, n, subst).steal();
}

extern "C" LEAN_EXPORT object * lean_expr_instantiate(b_obj_arg a, b_obj_arg subst) {
    return lean_expr_instantiate_core(a, lean_array_size(subst), lean_array_cptr(subst));
}

extern "C" LEAN_EXPORT object * lean_expr_instantiate_range(b_obj_arg a, b_obj_arg begin, b_obj_arg end, b_obj_arg subst) {
    if (!lean_is_scalar(begin) || !lean_is_scalar(end)) {
        lean_internal_panic("invalid range for Expr.instantiateRange");
    } else {
        usize sz = lean_array_size(subst);
        usize b  = lean_unbox(begin);
        usize e  = lean_unbox(end);
        if (b > e || e > sz) {
            lean_internal_panic("invalid range for Expr.instantiateRange");
        }
        return lean_expr_instantiate_core(a, e - b, lean_array_cptr(subst) + b);
    }
}

expr instantiate_rev(expr const & a, size_t n, expr const * subst) {
    return instantiate_core<true>(a, 0, n, subst);
}

static object * lean_expr_instantiate_rev_core(object * a0, size_t n, object ** subst) {
    return instantiate_core<true>(TO_REF(expr, a0), 0, n, subst).steal();
}

extern "C" LEAN_EXPORT object * lean_expr_instantiate_rev(b_obj_arg a, b_obj_arg subst) {
    return lean_expr_instantiate_rev_core(a, lean_array_size(subst), lean_array_cptr(subst));
}

extern "C" LEAN_EXPORT object * lean_expr_instantiate_rev_range(b_obj_arg a, b_obj_arg begin, b_obj_arg end, b_obj_arg subst) {
    if (!lean_is_scalar(begin) || !lean_is_scalar(end)) {
        lean_internal_panic("invalid range for Expr.instantiateRevRange");
    } else {
        usize sz = lean_array_size(subst);
        usize b  = lean_unbox(begin);
        usize e  = lean_unbox(end);
        if (b > e || e > sz) {
            lean_internal_panic("invalid range for Expr.instantiateRevRange");
        }
        return lean_expr_instantiate_rev_core(a, e - b, lean_array_cptr(subst) + b);
    }
}

static expr apply_beta_rec(expr e, size_t i, size_t num_rev_args, expr const * rev_args, bool preserve_data, bool zeta) {
    if (is_lambda(e)) {
        if (i + 1 < num_rev_args) {
            return apply_beta_rec(binding_body(e), i+1, num_rev_args, rev_args, preserve_data, zeta);
        } else {
            return instantiate(binding_body(e), num_rev_args, rev_args);
        }
    } else if (is_let(e)) {
        if (zeta && i < num_rev_args) {
            return apply_beta_rec(instantiate(let_body(e), let_value(e)), i, num_rev_args, rev_args, preserve_data, zeta);
        } else {
            size_t n = num_rev_args - i;
            return mk_rev_app(instantiate(e, i, rev_args + n), n, rev_args);
        }
    } else if (is_mdata(e)) {
        if (preserve_data) {
            size_t n = num_rev_args - i;
            return mk_rev_app(instantiate(e, i, rev_args + n), n, rev_args);
        } else {
            return apply_beta_rec(mdata_expr(e), i, num_rev_args, rev_args, preserve_data, zeta);
        }
    } else {
        size_t n = num_rev_args - i;
        return mk_rev_app(instantiate(e, i, rev_args + n), n, rev_args);
    }
}

expr apply_beta(expr f, size_t num_rev_args, expr const * rev_args, bool preserve_data, bool zeta) {
    if (num_rev_args == 0) return f;
    return apply_beta_rec(f, 0, num_rev_args, rev_args, preserve_data, zeta);
}

expr cheap_beta_reduce(expr const & e) {
    if (!is_app(e)) return e;
    expr fn = get_app_fn(e);
    if (!is_lambda(fn)) return e;
    buffer<expr> args;
    get_app_args(e, args);
    size_t i = 0;
    while (is_lambda(fn) && i < args.size()) {
        i++;
        fn = binding_body(fn);
    }
    if (!has_loose_bvars(fn)) {
        return mk_app(fn, args.size() - i, args.data() + i);
    } else if (is_bvar(fn)) {
        lean_assert(bvar_idx(fn) < i);
        return mk_app(args[i - bvar_idx(fn).get_small_value() - 1], args.size() - i, args.data() + i);
    } else {
        return e;
    }
}

// As `instantiate(level, ps, ls)`, without an indirect call at every node.
static level instantiate_level(level const & l, names const & ps, levels const & ls) {
    if (!has_param(l)) return l;
    switch (l.kind()) {
    case level_kind::Param: {
        names const * p = &ps;
        levels const * u = &ls;
        for (; !is_nil(*p) && !is_nil(*u); p = &tail(*p), u = &tail(*u))
            if (head(*p) == param_id(l)) return head(*u);
        return l;
    }
    case level_kind::Succ:
        return update_succ(l, instantiate_level(succ_of(l), ps, ls));
    case level_kind::Max: case level_kind::IMax: {
        level l1 = instantiate_level(level_lhs(l), ps, ls);
        level l2 = instantiate_level(level_rhs(l), ps, ls);
        return update_max(l, l1, l2);
    }
    case level_kind::Zero: case level_kind::MVar:
        return l;
    }
    lean_unreachable(); // LCOV_EXCL_LINE
}

// Keeps `map_reuse`'s buffer out of `replace_tpl`'s recursive stack frame.
__attribute__((noinline))
static expr instantiate_const_lparams(expr const & e, names const & lps, levels const & ls) {
    return update_constant(e, map_reuse(const_levels(e), [&](level const & l) { return instantiate_level(l, lps, ls); }));
}

static expr instantiate_lparams_core(expr const & e, names const & lps, levels const & ls) {
    return replace_no_offset_tpl(e, [&](expr const & e, unsigned) -> optional<expr> {
            if (is_constant(e)) {
                return some_expr(instantiate_const_lparams(e, lps, ls));
            } else if (is_sort(e)) {
                return some_expr(update_sort(e, instantiate_level(sort_level(e), lps, ls)));
            } else {
                return none_expr();
            }
        }, [](expr const & e, unsigned) { return !has_param_univ(e); });
}

// Direct mapped. Every checker instantiates the same library signatures, values and
// recursor rules, mostly at the same few levels. The parameter names belong to the
// key: compaction shares one expression between declarations that bind them differently.
struct lparams_cache {
    struct entry {
        expr   source;
        names  params;
        levels args;
        expr   result;
    };
    std::unique_ptr<optional<entry>[]> m_entries;
    size_t m_mask;

    explicit lparams_cache(size_t capacity) :
        m_entries(new optional<entry>[capacity]), m_mask(capacity - 1) {
        lean_assert(capacity && !(capacity & m_mask));
    }

    expr operator()(expr const & e, names const & ps, levels const & ls) {
        uint64_t h = reinterpret_cast<uintptr_t>(e.raw()) >> 3;
        for (level const & l : ls) h = h * 31 + hash(l);
        h *= 0x9E3779B97F4A7C15ull;
        auto & slot = m_entries[(h >> 32) & m_mask];
        if (slot && is_eqp(slot->source, e) &&
            (slot->params.raw() == ps.raw() || slot->params == ps) &&
            (slot->args.raw() == ls.raw() || slot->args == ls))
            return slot->result;
        expr r = instantiate_lparams_core(e, ps, ls);
        slot = entry{e, ps, ls, r};
        return r;
    }
};

static thread_local lparams_cache * g_lparams_cache = nullptr;

scope_lparams_cache::scope_lparams_cache(size_t capacity) :
    m_cache(g_lparams_cache ? nullptr : new lparams_cache(capacity)) {
    if (m_cache) g_lparams_cache = m_cache;
}

scope_lparams_cache::~scope_lparams_cache() {
    if (!m_cache) return;
    g_lparams_cache = nullptr;
    delete m_cache;
}

expr instantiate_lparams(expr const & e, names const & lps, levels const & ls) {
    if (!has_param_univ(e))
        return e;
    if (auto * cache = g_lparams_cache)
        return (*cache)(e, lps, ls);
    return instantiate_lparams_core(e, lps, ls);
}

expr instantiate_type_lparams(constant_info const & info, levels const & ls) {
    if (info.get_num_lparams() != length(ls))
        lean_internal_panic("#universes mismatch at instantiateTypeLevelParams");
    if (is_nil(ls) || !has_param_univ(info.get_type()))
        return info.get_type();
    return instantiate_lparams(info.get_type(), info.get_lparams(), ls);
}

expr instantiate_value_lparams(constant_info const & info, levels const & ls) {
    if (info.get_num_lparams() != length(ls))
        lean_internal_panic("#universes mismatch at instantiateValueLevelParams");
    if (!info.has_value())
        lean_internal_panic("definition/theorem expected at instantiateValueLevelParams");
    // A theorem signature may be visible before its body has passed replay.
    if (info.is_theorem())
        wait_for_replay_proof(info);
    if (is_nil(ls) || !has_param_univ(info.get_value()))
        return info.get_value();
    return instantiate_lparams(info.get_value(), info.get_lparams(), ls);
}

}
