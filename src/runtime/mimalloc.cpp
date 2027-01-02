/*
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Julia M. Himmel
*/

/*
Compiles all of mimalloc (`static.c`) together with the runtime's small-object allocation entry
point in a single translation unit so that mimalloc's allocation fast path inlines into it:
compiled Lean code reaches the allocator, including the heartbeat update, with a single call.
`static.c` must come first so that mimalloc's headers configure themselves from this variant's
`MI_*` flags (see `add_mimalloc_variant` in `CMakeLists.txt`) before `lean/mimalloc.h` is seen.
*/
#include <static.c>

// mimalloc's `atomic.h` already defined `_Atomic` for C++; `lean.h` redefines it identically
#undef _Atomic

#include <lean/lean.h>
#include "runtime/alloc.h"
#include "runtime/debug.h"

/* The initial cache value is mimalloc's read-only empty theap — the same sentinel mimalloc uses
   for its own default-theap thread-local: its free-page lookup always misses, routing allocations
   into the generic path, which handles an uninitialized theap. This keeps the fast path free of
   an initialization check while threads that skip `lean_mi_theap_cache_init` stay correct. The
   sentinel is internal to mimalloc but part of this translation unit. */
#ifdef _MSC_VER
extern "C" __declspec(thread) lean_runtime_tls lean_g_tls = { 0, (mi_theap_t*)&_mi_theap_empty };
#else
extern "C" __thread lean_runtime_tls lean_g_tls = { 0, (mi_theap_t*)&_mi_theap_empty };
#endif

extern "C" void lean_mi_theap_cache_init(void) {
    lean_g_tls.mi_theap_default = mi_theap_get_default();
}

/* Without mimalloc's checks, blocks can be taken from and returned to the free list of a page directly. */
#define LEAN_MI_DIRECT (MI_SECURE == 0 && MI_DEBUG == 0 && !MI_PADDING && !MI_GUARDED && !MI_STAT)

/* `m_cs_sz` must be the exact (aligned) requested size, not mimalloc's potentially larger block size:
   `lean_small_object_size` and `leangz` rely on it. */
static inline lean_object * init_small_object(void * mem, unsigned sz) {
    lean_object * o = (lean_object *)mem;
    o->m_cs_sz = sz;
    return o;
}

/* Out of line, so that the fast path needs no stack frame. */
static mi_decl_noinline lean_object * alloc_small_object(mi_theap_t * theap, unsigned sz) {
    void * mem = mi_theap_malloc_small(theap, sz);
    if (LEAN_UNLIKELY(mem == NULL)) lean_internal_panic_out_of_memory();
    return init_small_object(mem, sz);
}

extern "C" LEAN_EXPORT LEAN_ATTR_MALLOC lean_object * lean_alloc_small_object_core(unsigned sz) {
    lean_runtime_tls * tls = &lean_g_tls;
    tls->heartbeat++;
    lean_assert(sz > 0 && sz % LEAN_OBJECT_SIZE_DELTA == 0 && sz <= MI_SMALL_SIZE_MAX);
    /* Feeding the cached theap into mimalloc saves the load of mimalloc's own thread-local: the
       heartbeat update and the theap read share one TLS address computation. */
#if LEAN_MI_DIRECT
    mi_page_t * page = _mi_theap_get_free_small_page(tls->mi_theap_default, sz);
    void * mem = page->free;
    if (LEAN_LIKELY(mem != NULL)) {
        mi_block_t * next = mi_block_next(page, (mi_block_t *)mem);
        page->free = next;
        page->used++;
        /* The next allocation reads the link in this block and then initializes it. */
        __builtin_prefetch(next, 1);
        return init_small_object(mem, sz);
    }
#endif
    return alloc_small_object(tls->mi_theap_default, sz);
}

/* `mi_free` for objects, except that the block is the next one to be allocated from its page.
   mimalloc collects freed blocks in a separate list, which it only turns to once the page has no other
   free blocks. Most Lean objects are short-lived, and cycling through the whole page for them makes
   many allocations miss the cache. */
extern "C" LEAN_EXPORT void lean_free_small_object_core(lean_object * o) {
#if LEAN_MI_DIRECT
    mi_page_t * page = _mi_ptr_page(o);
    // zero if the page belongs to this thread and has no flags, see `mi_free`
    if (LEAN_LIKELY((_mi_prim_thread_id() ^ mi_page_xthread_id(page)) == 0)) {
        mi_block_t * block = (mi_block_t *)o;
        mi_block_set_next(page, block, page->free);
        page->free = block;
        page->free_is_zero = false;
        if (LEAN_UNLIKELY(--page->used == 0) && page->retire_expire == 0)
            _mi_page_retire(page);
        return;
    }
#endif
    mi_free(o);
}
