/*
Copyright (c) 2027 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/
#include <algorithm>
#include <memory>
#include <vector>
#include <lean/lean.h>

namespace lean {
/*
Merging and searching the constant name tries of imported modules, see `Lean/ConstTrie.lean`. The
Lean definitions there are the specification of the functions exported here.

Almost all children visited while importing belong to a single module, and a merged node is rarely
expanded. So candidates are kept in flat arrays, and only what becomes part of the resulting tree
is allocated.

  ConstTrie     leaf key val | inner key children | node key val children
  ImportedTree  mod modIdx trie | merged key entry? children | lazy key entry? (Thunk children)
*/
namespace {
inline b_lean_obj_res trie_key(b_lean_obj_arg t) { return lean_ctor_get(t, 0); }

/* The value of a node, or null. */
inline lean_object * trie_val(b_lean_obj_arg t) {
    return lean_ptr_tag(t) == 1 ? nullptr : lean_ctor_get(t, 1);
}

/* The children of a node, or null for a leaf. */
inline lean_object * trie_children(b_lean_obj_arg t) {
    switch (lean_ptr_tag(t)) {
    case 0:  return nullptr;
    case 1:  return lean_ctor_get(t, 1);
    default: return lean_ctor_get(t, 2);
    }
}

/* `lastPartEq`: whether two names with the same prefix are equal. */
inline bool last_part_eq(b_lean_obj_arg n, b_lean_obj_arg m) {
    if (n == m) return true;
    if (lean_is_scalar(n) || lean_is_scalar(m) || lean_ptr_tag(n) != lean_ptr_tag(m)) return false;
    b_lean_obj_arg p = lean_ctor_get(n, 1);
    b_lean_obj_arg q = lean_ctor_get(m, 1);
    return lean_ptr_tag(n) == 1 ? lean_string_eq(p, q) : lean_nat_eq(p, q);
}

/* A subtree of the module with index `m_mod`, and the hash of its key. */
struct cand {
    uint64_t      m_hash;
    lean_object * m_tree;
    lean_object * m_mod;
};

/* Memory for `n` candidates, on the stack if there are few. */
class cand_buffer {
    static constexpr size_t num_local = 32;
    cand m_local[num_local];
    std::unique_ptr<cand[]> m_heap;
public:
    cand * get(size_t n) {
        if (n <= num_local) return m_local;
        m_heap.reset(new cand[n]);
        return m_heap.get();
    }
};

inline void insertion_sort(cand * b, cand * e) {
    for (cand * i = b; i < e; i++) {
        cand x = *i;
        cand * j = i;
        for (; j > b && x.m_hash < j[-1].m_hash; j--) *j = j[-1];
        *j = x;
    }
}

/* The children of the nodes `cs` of several modules for one prefix. */
class children {
    cand_buffer m_all_buffer;
    cand_buffer m_sorted_buffer;
    cand * m_it;
    cand * m_end;

    /* Sorts by hash, keeping the order of equal ones. Hashes of names are spread evenly, so their
       leading bits nearly determine the position. */
    cand * sort(cand * all, size_t n) {
        constexpr size_t small = 24;
        if (n <= small) {
            insertion_sort(all, all + n);
            return all;
        }
        unsigned bits = std::min(16u, 64u - static_cast<unsigned>(__builtin_clzll(n)) - 1u);
        std::vector<uint32_t> ends((size_t(1) << bits) + 1, 0);
        for (size_t i = 0; i < n; i++) ends[(all[i].m_hash >> (64 - bits)) + 1]++;
        for (size_t i = 1; i < ends.size(); i++) ends[i] += ends[i - 1];
        cand * r = m_sorted_buffer.get(n);
        // afterwards, `ends[b]` is the end of bucket `b`
        for (size_t i = 0; i < n; i++) r[ends[all[i].m_hash >> (64 - bits)]++] = all[i];
        uint32_t begin = 0;
        for (size_t b = 0; b + 1 < ends.size(); b++) {
            uint32_t end = ends[b];
            if (end - begin <= small)
                insertion_sort(r + begin, r + end);
            else
                std::stable_sort(r + begin, r + end,
                                 [](cand const & x, cand const & y) { return x.m_hash < y.m_hash; });
            begin = end;
        }
        return r;
    }

public:
    children(cand const * cs, size_t num_cs) {
        size_t n = 0;
        for (size_t i = 0; i < num_cs; i++)
            if (lean_object * a = trie_children(cs[i].m_tree)) n += lean_array_size(a);
        if (n > UINT32_MAX) lean_internal_panic("too many imported constants");
        cand * all = m_all_buffer.get(n);
        cand * out = all;
        for (size_t i = 0; i < num_cs; i++) {
            lean_object * a = trie_children(cs[i].m_tree);
            if (!a) continue;
            lean_object ** it = lean_array_cptr(a);
            size_t sz = lean_array_size(a);
            for (size_t j = 0; j < sz; j++) {
                // The nodes and names are spread over the mapped files.
                if (j + 12 < sz) __builtin_prefetch(it[j + 12]);
                if (j + 6 < sz) __builtin_prefetch(lean_ctor_obj_cptr(trie_key(it[j + 6])) + 2);
                *out++ = { lean_name_hash(trie_key(it[j])), it[j], cs[i].m_mod };
            }
        }
        m_it = sort(all, n);
        m_end = m_it + n;
    }
    children(children const &) = delete;
    children & operator=(children const &) = delete;

    /* An upper bound for the number of groups if no hashes collide. */
    size_t num_hashes() const {
        size_t n = 0;
        for (cand * i = m_it; i < m_end; i++) n += i == m_it || i->m_hash != i[-1].m_hash;
        return n;
    }

    /* Calls `f(group, size)` for the children sharing a key, in the order of `foldChildGroups`:
       by hash, then by first occurrence, with the children in module order. */
    template<typename F> void for_each_group(F const & f) {
        for (cand * b = m_it; b < m_end;) {
            cand * e = b + 1;
            while (e < m_end && e->m_hash == b->m_hash) e++;
            while (b < e) {
                // Different keys rarely have the same hash, so usually nothing moves here.
                lean_object * key = trie_key(b->m_tree);
                cand * g = std::stable_partition(b + 1, e, [&](cand const & c) {
                        return last_part_eq(trie_key(c.m_tree), key);
                    });
                f(const_cast<cand const *>(b), static_cast<size_t>(g - b));
                b = g;
            }
        }
    }
};

lean_object * mk_pair(b_lean_obj_arg a, b_lean_obj_arg b) {
    lean_object * r = lean_alloc_ctor(0, 2, 0);
    lean_inc(a);
    lean_inc(b);
    lean_ctor_set(r, 0, a);
    lean_ctor_set(r, 1, b);
    return r;
}

/* The values of the nodes `cs` with their module indices, `n` many. */
lean_object * mk_entries(cand const * cs, size_t num_cs, size_t n) {
    lean_object * r = lean_alloc_array(n, n);
    size_t j = 0;
    for (size_t i = 0; i < num_cs; i++)
        if (lean_object * v = trie_val(cs[i].m_tree)) lean_array_cptr(r)[j++] = mk_pair(v, cs[i].m_mod);
    return r;
}

size_t count_entries(cand const * cs, size_t num_cs) {
    size_t n = 0;
    for (size_t i = 0; i < num_cs; i++) n += trie_val(cs[i].m_tree) != nullptr;
    return n;
}

/* The elements of an `Array (Nat × ConstTrie α)`. */
std::vector<cand> get_cands(b_lean_obj_arg cs) {
    std::vector<cand> r;
    r.reserve(lean_array_size(cs));
    for (size_t i = 0; i < lean_array_size(cs); i++) {
        lean_object * p = lean_array_cptr(cs)[i];
        r.push_back({ 0, lean_ctor_get(p, 1), lean_ctor_get(p, 0) });
    }
    return r;
}

void collect_dups(b_lean_obj_arg covered, b_lean_obj_arg key, cand const * cs, size_t num_cs, lean_object *& acc) {
    if (size_t n = lean_array_size(covered)) {
        uint64_t common = ~static_cast<uint64_t>(0);
        for (size_t i = 0; i < num_cs && common; i++) {
            size_t m = lean_is_scalar(cs[i].m_mod) ? lean_unbox(cs[i].m_mod) : n;
            common &= m < n ? lean_unbox_uint64(lean_array_cptr(covered)[m]) : 0;
        }
        if (common) return;
    }
    size_t num_entries = count_entries(cs, num_cs);
    if (num_entries > 1) {
        lean_object * d = lean_alloc_ctor(0, 2, 0);
        lean_inc(key);
        lean_ctor_set(d, 0, key);
        lean_ctor_set(d, 1, mk_entries(cs, num_cs, num_entries));
        acc = lean_array_push(acc, d);
    }
    children(cs, num_cs).for_each_group([&](cand const * g, size_t n) {
            if (n > 1) collect_dups(covered, trie_key(g->m_tree), g, n, acc);
        });
}

lean_object * merge(b_lean_obj_arg resolve, b_lean_obj_arg key, cand const * cs, size_t num_cs);
}

/* The closure of a `lazy` node: its children, as an array of `ImportedTree`s. `cs` alternates module
   indices and tries. Not static, so that the closure can be saved in an incremental snapshot. */
extern "C" LEAN_EXPORT lean_obj_res lean_const_trie_expand(lean_obj_arg resolve, lean_obj_arg cs, lean_obj_arg) {
    size_t num_cs = lean_array_size(cs) / 2;
    lean_object * r;
    {
        cand_buffer buffer;
        cand * it = buffer.get(num_cs);
        for (size_t i = 0; i < num_cs; i++)
            it[i] = { 0, lean_array_cptr(cs)[2*i + 1], lean_array_cptr(cs)[2*i] };
        children all(it, num_cs);
        r = lean_alloc_array(0, all.num_hashes());
        all.for_each_group([&](cand const * g, size_t n) {
                r = lean_array_push(r, n == 1 ? mk_pair(g->m_mod, g->m_tree)
                                              : merge(resolve, trie_key(g->m_tree), g, n));
            });
    }
    lean_dec_ref(cs);
    lean_dec(resolve);
    return r;
}

namespace {
/* `mergeLazy` for several candidates. */
lean_object * merge(b_lean_obj_arg resolve, b_lean_obj_arg key, cand const * cs, size_t num_cs) {
    lean_object * entry = lean_box(0);
    size_t num_entries = count_entries(cs, num_cs);
    if (num_entries == 1) {
        for (size_t i = 0; i < num_cs; i++) {
            if (lean_object * v = trie_val(cs[i].m_tree)) {
                entry = lean_alloc_ctor(1, 1, 0);
                lean_ctor_set(entry, 0, mk_pair(v, cs[i].m_mod));
                break;
            }
        }
    } else if (num_entries > 1) {
        lean_inc(resolve);
        entry = lean_apply_1(resolve, mk_entries(cs, num_cs, num_entries));
    }
    lean_object * flat = lean_alloc_array(2 * num_cs, 2 * num_cs);
    for (size_t i = 0; i < num_cs; i++) {
        lean_inc(cs[i].m_mod);
        lean_inc(cs[i].m_tree);
        lean_array_cptr(flat)[2*i] = cs[i].m_mod;
        lean_array_cptr(flat)[2*i + 1] = cs[i].m_tree;
    }
    lean_object * c = lean_alloc_closure(reinterpret_cast<void *>(lean_const_trie_expand), 3, 2);
    lean_inc(resolve);
    lean_closure_set(c, 0, resolve);
    lean_closure_set(c, 1, flat);
    lean_object * r = lean_alloc_ctor(2, 3, 0);
    lean_inc(key);
    lean_ctor_set(r, 0, key);
    lean_ctor_set(r, 1, entry);
    lean_ctor_set(r, 2, lean_mk_thunk(c));
    return r;
}

inline b_lean_obj_res imported_key(b_lean_obj_arg t) {
    return trie_key(lean_ptr_tag(t) == 0 ? lean_ctor_get(t, 1) : t);
}

/* `findChildIdx?`: the child for `n` of a node for the prefix of `n`, or null. The first steps
   interpolate, as hashes are spread evenly, and the remaining ones bisect. */
template<b_lean_obj_res key_of(b_lean_obj_arg)>
lean_object * find_child(b_lean_obj_arg cs, b_lean_obj_arg n) {
    lean_object ** it = lean_array_cptr(cs);
    size_t sz = lean_array_size(cs);
    uint64_t h = lean_name_hash(n);
    // All hashes before `lo` are below `h` and at least `h_lo`, all from `hi` on are at least `h`
    // and at most `h_hi`.
    size_t lo = 0, hi = sz;
    uint64_t h_lo = 0, h_hi = UINT64_MAX;
    for (unsigned step = 0; lo < hi; step++) {
        size_t mid = lo + (hi - lo) / 2;
        if (step < 4 && hi - lo > 4 && h_lo < h_hi) {
            double d = static_cast<double>(h - h_lo) / static_cast<double>(h_hi - h_lo);
            mid = lo + std::min(static_cast<size_t>(d * static_cast<double>(hi - lo)), hi - lo - 1);
        }
        uint64_t k = lean_name_hash(key_of(it[mid]));
        if (k < h) {
            lo = mid + 1;
            h_lo = k;
        } else {
            hi = mid;
            h_hi = k;
        }
    }
    for (; lo < sz; lo++) {
        b_lean_obj_arg k = key_of(it[lo]);
        if (lean_name_hash(k) != h) break;
        if (last_part_eq(k, n)) return it[lo];
    }
    return nullptr;
}
}

/* ImportedConsts.collectDupsAux (covered : @& Array UInt64) (key : Name)
     (cands : @& Array (Nat × ConstTrie α)) (acc : Array (Duplicate α)) : Array (Duplicate α) */
extern "C" LEAN_EXPORT lean_obj_res lean_const_trie_collect_dups(b_lean_obj_arg covered, lean_obj_arg key,
        b_lean_obj_arg cands, lean_obj_arg acc) {
    std::vector<cand> cs = get_cands(cands);
    collect_dups(covered, key, cs.data(), cs.size(), acc);
    lean_dec(key);
    return acc;
}

/* ImportedConsts.mergeLazy (resolve : Array (α × Nat) → Option (α × Nat)) (key : Name)
     (cands : Array (Nat × ConstTrie α)) : ImportedTree α */
extern "C" LEAN_EXPORT lean_obj_res lean_const_trie_merge_lazy(lean_obj_arg resolve, lean_obj_arg key,
        lean_obj_arg cands) {
    lean_object * r;
    {
        std::vector<cand> cs = get_cands(cands);
        r = cs.size() == 1 ? mk_pair(cs[0].m_mod, cs[0].m_tree) : merge(resolve, key, cs.data(), cs.size());
    }
    lean_dec_ref(cands);
    lean_dec(key);
    lean_dec(resolve);
    return r;
}

static lean_obj_res find_entry(b_lean_obj_arg t, b_lean_obj_arg n) {
    // the prefixes of `n`, innermost first
    lean_object * local[32];
    std::vector<lean_object *> heap;
    size_t depth = 0;
    for (lean_object * p = n; !lean_is_scalar(p); p = lean_ctor_get(p, 0)) depth++;
    lean_object ** path = local;
    if (depth > 32) {
        heap.resize(depth);
        path = heap.data();
    }
    depth = 0;
    for (lean_object * p = n; !lean_is_scalar(p); p = lean_ctor_get(p, 0)) path[depth++] = p;

    while (lean_ptr_tag(t) != 0) {
        if (depth == 0) {
            lean_object * e = lean_ctor_get(t, 1);
            lean_inc(e);
            return e;
        }
        lean_object * cs = lean_ctor_get(t, 2);
        if (lean_ptr_tag(t) == 2) cs = lean_thunk_get(cs);
        t = find_child<imported_key>(cs, path[--depth]);
        if (!t) return lean_box(0);
    }
    lean_object * mod = lean_ctor_get(t, 0);
    t = lean_ctor_get(t, 1);
    while (depth > 0) {
        lean_object * cs = trie_children(t);
        if (!cs) return lean_box(0);
        t = find_child<trie_key>(cs, path[--depth]);
        if (!t) return lean_box(0);
    }
    lean_object * v = trie_val(t);
    if (!v) return lean_box(0);
    lean_object * r = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(r, 0, mk_pair(v, mod));
    return r;
}

/* ImportedTree.findEntry? (t : ImportedTree α) (n : Name) : Option (α × Nat) */
extern "C" LEAN_EXPORT lean_obj_res lean_const_trie_find_entry(lean_obj_arg t, lean_obj_arg n) {
    lean_object * r = find_entry(t, n);
    lean_dec(n);
    lean_dec_ref(t);
    return r;
}
}
