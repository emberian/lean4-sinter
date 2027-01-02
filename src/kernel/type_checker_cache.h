/*
Copyright (c) 2026 Sinter contributors. Apache 2.0.
*/
#pragma once
#include <cstdlib>
#include <memory>
#include <new>
#include <type_traits>
#include <vector>
#include "kernel/declaration.h"
#include "kernel/expr.h"

namespace lean {
// Append-only caches scoped to a single checker. An open-addressed index of hashes and positions
// refers to entries in insertion order. Releasing them newest first walks memory in the order it
// was allocated, and leaves the allocator with warm blocks for the next declaration.
template<typename Value, bool Pair = false>
class type_checker_cache {
    struct entry {
        expr key;
        Value value;
        entry(expr const & k, Value const & v) : key(k), value(v) {}
    };
    struct slot {
        unsigned code; // 0 when empty
        unsigned pos;
    };
    std::unique_ptr<slot[]> m_slots;
    size_t m_capacity = 0;
    std::vector<entry> m_entries;

    static unsigned code(expr const & k, Value const * v) {
        unsigned h = hash(k);
        if constexpr (Pair) {
            unsigned h2 = hash(*v);
            if (h > h2) std::swap(h, h2);
            h = static_cast<unsigned>(hash(h, h2));
        }
        h ^= h >> 16;
        return h ? h : 1;
    }

    static bool same(entry const & e, expr const & k, Value const * v) {
        if constexpr (Pair) {
            return (e.key == k && e.value == *v) || (e.key == *v && e.value == k);
        } else {
            return is_eqp(e.key, k) || e.key == k;
        }
    }

    slot & probe(unsigned h, expr const & k, Value const * v) const {
        size_t mask = m_capacity - 1;
        size_t i = h & mask;
        while (true) {
            slot & s = m_slots[i];
            if (!s.code || (s.code == h && same(m_entries[s.pos], k, v))) return s;
            i = (i + 1) & mask;
        }
    }

    void grow() {
        size_t n = m_capacity ? 2 * m_capacity : 8;
        auto slots = std::make_unique<slot[]>(n);
        m_entries.reserve(2 * n / 3 + 1);
        for (size_t i = 0; i < m_capacity; ++i) {
            slot const & old = m_slots[i];
            if (!old.code) continue;
            size_t j = old.code & (n - 1);
            while (slots[j].code) j = (j + 1) & (n - 1);
            slots[j] = old;
        }
        m_slots = std::move(slots);
        m_capacity = n;
    }
public:
    type_checker_cache() = default;
    type_checker_cache(type_checker_cache const &) = delete;
    ~type_checker_cache() { while (!m_entries.empty()) m_entries.pop_back(); }

    // Results are borrowed only until the next insertion.
    Value const * find(expr const & k) const {
        static_assert(!Pair);
        if (m_entries.empty()) return nullptr;
        auto & s = probe(code(k, nullptr), k, nullptr);
        return s.code ? &m_entries[s.pos].value : nullptr;
    }

    bool contains(expr const & a, expr const & b) const {
        static_assert(Pair);
        return !m_entries.empty() && probe(code(a, &b), a, &b).code;
    }

    void insert(expr const & k, Value const & v) {
        if (3 * m_entries.size() >= 2 * m_capacity) grow();
        unsigned h = code(k, &v);
        auto & s = probe(h, k, &v);
        if (s.code) return;
        s.pos = static_cast<unsigned>(m_entries.size());
        m_entries.emplace_back(k, v);
        s.code = h;
    }
};

/* Fixed-size table that keeps the most recent entry per slot. Losing an entry only costs time,
   so it can outlive a declaration without growing. */
template<typename Key, typename Value, unsigned LogSize, bool Pair = false>
class closed_table {
    static_assert(!Pair || std::is_same_v<Key, Value>);
    struct slot {
        unsigned code; // 0 when empty
        alignas(Key) unsigned char key[sizeof(Key)];
        alignas(Value) unsigned char value[sizeof(Value)];
        Key & k() { return *std::launder(reinterpret_cast<Key *>(key)); }
        Value & v() { return *std::launder(reinterpret_cast<Value *>(value)); }
    };
    static constexpr size_t size = size_t(1) << LogSize;
    struct release { void operator()(slot * p) const { std::free(p); } };
    // Zeroed pages are only touched as slots fill up.
    std::unique_ptr<slot[], release> m_slots;
    std::vector<unsigned> m_used;

    static unsigned code(Key const & k, Key const * other) {
        unsigned h = hash_of(k);
        if (other) {
            unsigned h2 = hash_of(*other);
            if (h > h2) std::swap(h, h2);
            h = static_cast<unsigned>(hash(h, h2));
        }
        h ^= h >> 16;
        return h ? h : 1;
    }
    static unsigned hash_of(expr const & e) { return hash(e); }
    static unsigned hash_of(name const & n) { return n.hash(); }
    static bool same(Key const & a, Key const & b) { return a.raw() == b.raw() || a == b; }
public:
    closed_table() : m_slots(static_cast<slot *>(std::calloc(size, sizeof(slot)))) {
        if (!m_slots) throw std::bad_alloc();
    }
    closed_table(closed_table const &) = delete;
    ~closed_table() { clear(); }

    // Results are borrowed until the next insertion.
    Value const * find(Key const & k) const {
        static_assert(!Pair);
        unsigned h = code(k, nullptr);
        auto & s = m_slots[h & (size - 1)];
        return s.code == h && same(s.k(), k) ? &s.v() : nullptr;
    }

    bool contains(Key const & a, Key const & b) const {
        static_assert(Pair);
        unsigned h = code(a, &b);
        auto & s = m_slots[h & (size - 1)];
        return s.code == h && ((same(s.k(), a) && same(s.v(), b)) || (same(s.k(), b) && same(s.v(), a)));
    }

    void insert(Key const & k, Value const & v) {
        unsigned h;
        if constexpr (Pair) h = code(k, &v); else h = code(k, nullptr);
        auto & s = m_slots[h & (size - 1)];
        if (s.code) {
            s.k() = k;
            s.v() = v;
        } else {
            m_used.push_back(h & (size - 1));
            new (s.key) Key(k);
            new (s.value) Value(v);
        }
        s.code = h;
    }

    void clear() {
        for (unsigned i : m_used) {
            auto & s = m_slots[i];
            s.k().~Key();
            s.v().~Value();
            s.code = 0;
        }
        m_used.clear();
    }
};

/* Results that stay valid while an environment is extended by checked declarations. Names are never
   redefined along such a chain, so unfolding, reduction and inferred types of a closed term only
   depend on the term. The owner must clear the cache before using it with any other environment.

   Nothing here depends on the universe parameters or the safety level of a declaration: the results
   of `check` are never kept, so every declaration is still checked in full. */
class closed_cache {
    bool const m_shared;
    template<typename T> void publish(T const & v) const {
        if constexpr (std::is_base_of_v<object_ref, T>)
            if (m_shared) mark_mt(v.raw());
    }
public:
    closed_table<expr, expr, 14>          m_infer_type;
    closed_table<expr, expr, 14>          m_whnf;
    closed_table<expr, expr, 12>          m_unfold;
    closed_table<expr, bool, 14>          m_is_prop;
    closed_table<expr, expr, 14, true>    m_success;
    closed_table<name, constant_info, 13> m_constants;

    /* A shared cache may move to, or be cleared by, another thread between two declarations. */
    explicit closed_cache(bool shared) : m_shared(shared) {}

    static bool accepts(expr const & e) { return !has_fvar(e) && !has_mvar(e) && !has_loose_bvars(e); }

    template<typename Table, typename K, typename V>
    void insert(Table & table, K const & k, V const & v) {
        publish(k);
        publish(v);
        table.insert(k, v);
    }

    void clear() {
        m_infer_type.clear();
        m_whnf.clear();
        m_unfold.clear();
        m_is_prop.clear();
        m_success.clear();
        m_constants.clear();
    }
};
}
