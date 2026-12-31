/*
Copyright (c) 2026 Sinter contributors. Apache 2.0.
*/
#pragma once
#include <memory>
#include <new>
#include "kernel/expr.h"

namespace lean {
// Append-only caches scoped to a single checker. The hash is also the
// occupancy marker. Empty slots never construct or retain Lean objects.
template<typename Value, bool Pair = false>
class type_checker_cache {
    struct entry {
        expr key;
        Value value;
    };
    struct slot {
        unsigned code = 0;
        union { entry data; };
        slot() noexcept {}
        ~slot() { if (code) data.~entry(); }
    };
    std::unique_ptr<slot[]> m_slots;
    size_t m_capacity = 0;
    size_t m_count = 0;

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
            if (!s.code || (s.code == h && same(s.data, k, v))) return s;
            i = (i + 1) & mask;
        }
    }

    void grow() {
        size_t n = m_capacity ? 2 * m_capacity : 8;
        auto slots = std::make_unique<slot[]>(n);
        for (size_t i = 0; i < m_capacity; ++i) {
            slot & old = m_slots[i];
            if (!old.code) continue;
            size_t j = old.code & (n - 1);
            while (slots[j].code) j = (j + 1) & (n - 1);
            new (&slots[j].data) entry(std::move(old.data));
            slots[j].code = old.code;
        }
        m_slots = std::move(slots);
        m_capacity = n;
    }
public:
    // Results are borrowed only until the next insertion.
    Value const * find(expr const & k) const {
        static_assert(!Pair);
        if (!m_count) return nullptr;
        auto & s = probe(code(k, nullptr), k, nullptr);
        return s.code ? &s.data.value : nullptr;
    }

    bool contains(expr const & a, expr const & b) const {
        static_assert(Pair);
        return m_count && probe(code(a, &b), a, &b).code;
    }

    void insert(expr const & k, Value const & v) {
        if (3 * m_count >= 2 * m_capacity) grow();
        unsigned h = code(k, &v);
        auto & s = probe(h, k, &v);
        if (s.code) return;
        new (&s.data) entry{k, v};
        s.code = h;
        ++m_count;
    }
};
}
