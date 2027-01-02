/*
Copyright (c) 2027 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/
#include <atomic>
#include <cstdlib>
#include <cstring>
#include <memory>
#include <lean/lean.h>
#include "runtime/alloc.h"


namespace lean {
extern "C" uint8_t lean_level_eq(lean_object * l1, lean_object * l2);

namespace {
// Incremented before a region is unmapped. Table entries from before may refer to objects in it.
std::atomic<size_t> g_epoch(0);

/*
Facts about imported constants that the elaborator would otherwise derive at every step.

A fact is a function of a name and of two objects, such as the state of an environment extension.
The table owns these two, which makes them immutable and keeps their addresses from being reused, so
comparing addresses is enough: a changed or restored state is another object, and starts a new
generation. Names are not owned and must be persistent. Callers keep the computation of a fact out
of the heartbeats, which must not depend on what the thread did before.
*/
struct fact_table {
    struct slot {
        lean_object * m_name;
        uint32_t      m_gen;
        uint32_t      m_val;
    };
    static constexpr unsigned log_num_slots = 10;
    lean_object * m_a = nullptr;
    lean_object * m_b = nullptr;
    size_t        m_epoch = 0;
    uint32_t      m_gen = 0;
    slot          m_slots[1 << log_num_slots] = {};

    slot & probe(lean_object * n) {
        return m_slots[((reinterpret_cast<uintptr_t>(n) >> 3) * 0x9E3779B97F4A7C15ull) >> (64 - log_num_slots)];
    }

    // The old owners may contain objects of an unmapped region after `g_epoch` changed.
    void release() {
        if (m_a && m_epoch == g_epoch.load()) {
            lean_dec(m_a);
            lean_dec(m_b);
        }
        m_a = m_b = nullptr;
    }

    void restart(lean_object * a, lean_object * b) {
        lean_inc(a);
        lean_inc(b);
        release();
        m_a = a;
        m_b = b;
        m_epoch = g_epoch.load();
        if (++m_gen == 0) {
            memset(m_slots, 0, sizeof(m_slots));
            m_gen = 1;
        }
    }

    ~fact_table() { release(); }
};

constexpr size_t num_fact_kinds = 2;
thread_local std::unique_ptr<fact_table> g_facts[num_fact_kinds];

/*
Instances of universe polymorphic types and bodies of imported constants.

`CoreM` keeps one instance per constant, and forgets all of them whenever the environment changes.
The instance only depends on the arguments, so it can be reused across declarations, rollbacks and
elaboration contexts. An entry is keyed by the addresses of the expression and its parameter names,
which must be persistent, and by the levels. It owns the levels and the instance.
*/
struct instance_slot {
    lean_object * m_e;
    lean_object * m_ps;
    lean_object * m_us;
    lean_object * m_r;
};

constexpr unsigned log_num_slots = 11;

struct instance_table {
    instance_slot * m_slots = nullptr;
    size_t m_epoch = 0;

    void reset(size_t epoch) {
        // Counting references would read the unmapped objects, so this leaks the old entries.
        free(m_slots);
        m_slots = static_cast<instance_slot *>(calloc(size_t(1) << log_num_slots, sizeof(instance_slot)));
        if (!m_slots)
            lean_internal_panic_out_of_memory();
        m_epoch = epoch;
    }

    ~instance_table() {
        if (m_slots && m_epoch == g_epoch.load()) {
            for (size_t i = 0; i < (size_t(1) << log_num_slots); i++) {
                if (m_slots[i].m_e) {
                    lean_dec(m_slots[i].m_us);
                    lean_dec(m_slots[i].m_r);
                }
            }
        }
        free(m_slots);
        m_slots = nullptr;
    }
};

thread_local instance_table g_instances;

// `Level.Data`: the hash in the lower half, then `hasMVar` and `hasParam`. `Level.zero` is a scalar
// without data; any constant without these flags will do.
inline uint64_t level_data(b_lean_obj_arg l) {
    if (lean_is_scalar(l))
        return 2221;
    return lean_ctor_get_uint64(l, lean_ctor_num_objs(l) * sizeof(void *));
}

bool levels_eq(b_lean_obj_arg us, b_lean_obj_arg vs) {
    while (us != vs) {
        if (lean_is_scalar(us) || lean_is_scalar(vs))
            return false;
        b_lean_obj_arg u = lean_ctor_get(us, 0);
        b_lean_obj_arg v = lean_ctor_get(vs, 0);
        if (u != v && (level_data(u) != level_data(v) || !lean_level_eq(u, v)))
            return false;
        us = lean_ctor_get(us, 1);
        vs = lean_ctor_get(vs, 1);
    }
    return true;
}
}

/* Forgets everything that may refer to a region that is about to be unmapped. */
void meta_accel_before_region_free() {
    g_epoch.fetch_add(1);
}

/* factGet (kind : UInt8) (a : @& α) (b : @& β) (n : @& Name) : BaseIO UInt8

   The recorded fact, or zero. */
extern "C" LEAN_EXPORT uint8_t lean_meta_fact_get(uint8_t k, b_lean_obj_arg a, b_lean_obj_arg b, b_lean_obj_arg n) {
    fact_table * t = g_facts[k].get();
    if (!t || t->m_a != a || t->m_b != b || t->m_epoch != g_epoch.load(std::memory_order_relaxed))
        return 0;
    fact_table::slot & s = t->probe(n);
    return s.m_name == n && s.m_gen == t->m_gen ? s.m_val : 0;
}

/* factSet (kind : UInt8) (a : @& α) (b : @& β) (n : @& Name) (val : UInt8) : BaseIO Unit */
extern "C" LEAN_EXPORT lean_obj_res lean_meta_fact_set(uint8_t k, b_lean_obj_arg a, b_lean_obj_arg b,
        b_lean_obj_arg n, uint8_t val) {
    if (lean_is_scalar(n) || !lean_is_persistent(n))
        return lean_box(0);
    if (!g_facts[k])
        g_facts[k].reset(new fact_table());
    fact_table & t = *g_facts[k];
    if (t.m_a != a || t.m_b != b || t.m_epoch != g_epoch.load(std::memory_order_relaxed))
        t.restart(a, b);
    t.probe(n) = { n, t.m_gen, val };
    return lean_box(0);
}

#ifdef LEAN_META_WRAP
/*
Shortcuts for runtime functions the elaborator calls often, linked in front of the release archive
with `--wrap`. Each returns exactly what the wrapped function returns.
*/

extern "C" lean_obj_res __real_lean_expr_instantiate_level_params(
    b_lean_obj_arg e, b_lean_obj_arg ps, b_lean_obj_arg us);

extern "C" lean_obj_res __wrap_lean_expr_instantiate_level_params(
        b_lean_obj_arg e, b_lean_obj_arg ps, b_lean_obj_arg us) {
    if (lean_is_scalar(us) || !lean_is_persistent(e) || lean_is_scalar(ps) || !lean_is_persistent(ps))
        return __real_lean_expr_instantiate_level_params(e, ps, us);
    uint64_t h = reinterpret_cast<uintptr_t>(e) >> 3;
    for (b_lean_obj_arg it = us; !lean_is_scalar(it); it = lean_ctor_get(it, 1)) {
        uint64_t d = level_data(lean_ctor_get(it, 0));
        // levels with metavariables rarely occur twice
        if ((d >> 32) & 1)
            return __real_lean_expr_instantiate_level_params(e, ps, us);
        h = (h ^ static_cast<uint32_t>(d)) * 0x9E3779B97F4A7C15ull;
    }
    instance_table & t = g_instances;
    size_t epoch = g_epoch.load(std::memory_order_relaxed);
    if (LEAN_UNLIKELY(!t.m_slots || t.m_epoch != epoch))
        t.reset(epoch);
    instance_slot & s = t.m_slots[(h * 0x9E3779B97F4A7C15ull) >> (64 - log_num_slots)];
    if (s.m_e == e && s.m_ps == ps && levels_eq(s.m_us, us)) {
        lean_inc(s.m_r);
        return s.m_r;
    }
    // What this thread elaborated before must not influence the heartbeats.
    uint64_t heartbeats = get_num_heartbeats();
    lean_object * r = __real_lean_expr_instantiate_level_params(e, ps, us);
    set_heartbeats(heartbeats);
    lean_inc(us);
    lean_inc(r);
    instance_slot old = s;
    s = { e, ps, us, r };
    if (old.m_e) {
        lean_dec(old.m_us);
        lean_dec(old.m_r);
    }
    return r;
}

extern "C" lean_obj_res __real_lean_st_ref_get(b_lean_obj_arg ref);

/* Reading a shared reference takes its value out and puts it back to count the new reference. A
   scalar, such as the flag of an `IO.CancelToken`, has no references to count. */
extern "C" lean_obj_res __wrap_lean_st_ref_get(b_lean_obj_arg ref) {
    lean_object ** p = &lean_to_ref(ref)->m_value;
    if (LEAN_LIKELY(lean_is_st(ref))) {
        lean_object * v = *p;
        lean_inc(v);
        return v;
    }
    lean_object * v = __atomic_load_n(p, __ATOMIC_ACQUIRE);
    if (v && lean_is_scalar(v))
        return v;
    return __real_lean_st_ref_get(ref);
}
#endif
}
