/*
Copyright (c) 2027 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/
#include <vector>
#include <lean/lean.h>

namespace lean {
/*
groupModuleEntries (exts : @& Array Name) (entries : @& Array (Array (Name × Array EnvExtensionEntry))) :
    Array (Array (Array EnvExtensionEntry))

Importing Mathlib groups more than 10^5 pairs, whose names all live in different files. See
`Lean/Environment.lean` for the definition this implements.
*/
extern "C" LEAN_EXPORT lean_obj_res lean_group_module_entries(b_lean_obj_arg exts, b_lean_obj_arg entries) {
    size_t num_exts = lean_array_size(exts);
    size_t num_mods = lean_array_size(entries);
    // indices into `exts` plus one, by name hash; extension names are distinct
    size_t cap = 16;
    while (cap < 4 * num_exts) cap *= 2;
    struct slot { uint64_t m_hash; size_t m_ext; };
    std::vector<slot> table(cap, slot{0, 0});
    for (size_t i = 0; i < num_exts; i++) {
        uint64_t h = lean_name_hash(lean_array_cptr(exts)[i]);
        size_t s = h & (cap - 1);
        while (table[s].m_ext) s = (s + 1) & (cap - 1);
        table[s] = { h, i + 1 };
    }
    lean_object * none = lean_mk_empty_array();
    std::vector<lean_object *> groups(num_exts, nullptr);
    for (size_t m = 0; m < num_mods; m++) {
        lean_object * es = lean_array_cptr(entries)[m];
        size_t n = lean_array_size(es);
        lean_object ** it = lean_array_cptr(es);
        if (m + 2 < num_mods) __builtin_prefetch(lean_array_cptr(entries)[m + 2]);
        for (size_t j = 0; j < n; j++) {
            if (j + 4 < n) __builtin_prefetch(it[j + 4]);
            if (j + 2 < n) __builtin_prefetch(lean_ctor_get(it[j + 2], 0));
            b_lean_obj_arg name = lean_ctor_get(it[j], 0);
            uint64_t h = lean_name_hash(name);
            for (size_t s = h & (cap - 1); table[s].m_ext; s = (s + 1) & (cap - 1)) {
                size_t i = table[s].m_ext - 1;
                if (table[s].m_hash != h || !lean_name_eq(lean_array_cptr(exts)[i], name)) continue;
                lean_object *& g = groups[i];
                if (!g) {
                    g = lean_alloc_array(num_mods, num_mods);
                    for (size_t k = 0; k < num_mods; k++) lean_array_cptr(g)[k] = none;
                    lean_inc_n(none, num_mods);
                }
                lean_object * v = lean_ctor_get(it[j], 1);
                lean_inc(v);
                lean_dec(lean_array_cptr(g)[m]);
                lean_array_cptr(g)[m] = v;
                break;
            }
        }
    }
    lean_object * r = lean_alloc_array(num_exts, num_exts);
    for (size_t i = 0; i < num_exts; i++) {
        if (!groups[i]) lean_inc(none);
        lean_array_cptr(r)[i] = groups[i] ? groups[i] : none;
    }
    lean_dec(none);
    return r;
}
}
