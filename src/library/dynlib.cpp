/*
Copyright (c) 2021 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Leonardo de Moura, Mac Malone
*/
#include "runtime/io.h"
#include "runtime/object.h"
#include "runtime/sstream.h"
#include "runtime/exception.h"
#include "library/dynlib.h"
#include "library/ir_interpreter.h"

#ifdef LEAN_WINDOWS
#include <windows.h>
#else
#include <dlfcn.h>
#if defined(__GLIBC__) && defined(__x86_64__)
#include <link.h>
#include <cstring>
#endif
#endif

namespace lean {

#if defined(__GLIBC__) && defined(__x86_64__)
namespace {
// The main executable remains mapped for the life of the process. Only borrow
// its relocated dynamic tables, never those of unloadable plugins.
struct main_symbols {
    Elf64_Addr base = 0;
    Elf64_Sym const * symbols = nullptr;
    char const * strings = nullptr;
    uint32_t const * hash = nullptr;

    main_symbols() {
        dl_iterate_phdr([](dl_phdr_info * info, size_t, void * data) {
            if (*info->dlpi_name) return 1;
            auto & self = *static_cast<main_symbols *>(data);
            self.base = info->dlpi_addr;
            for (unsigned i = 0; i < info->dlpi_phnum; ++i) {
                auto const & ph = info->dlpi_phdr[i];
                if (ph.p_type != PT_DYNAMIC) continue;
                // glibc relocates dynamic pointers in writable dynamic sections.
                if (!(ph.p_flags & PF_W)) return 1;
                auto dyn = reinterpret_cast<Elf64_Dyn const *>(self.base + ph.p_vaddr);
                for (; dyn->d_tag != DT_NULL; ++dyn) {
                    auto ptr = dyn->d_un.d_ptr;
                    switch (dyn->d_tag) {
                    case DT_SYMTAB: self.symbols = reinterpret_cast<Elf64_Sym const *>(ptr); break;
                    case DT_STRTAB: self.strings = reinterpret_cast<char const *>(ptr); break;
                    case DT_GNU_HASH: self.hash = reinterpret_cast<uint32_t const *>(ptr); break;
                    }
                }
                break;
            }
            return 1;
        }, this);
    }
};
}

// dladdr1 searches by address, scanning hundreds of thousands of exported
// symbols. The metaprogram provider already has both the name and dlsym result.
// Verify both in the executable's GNU hash bucket or defer to the loader.
extern "C" LEAN_EXPORT Elf64_Sym const * lean_sinter_main_symbol(char const * name, void const * addr) {
    static main_symbols const main;
    auto table = main.hash;
    if (!table || !main.symbols || !main.strings || !table[0]) return nullptr;
    uint32_t h = 5381;
    for (auto p = reinterpret_cast<unsigned char const *>(name); *p; ++p)
        h = 33 * h + *p;
    // Four header words, a 64-bit bloom filter, then buckets and chains.
    auto buckets = table + 4 + 2 * table[2];
    auto chains = buckets + table[0];
    uint32_t i = buckets[h % table[0]];
    if (!i || i < table[1]) return nullptr;
    for (;; ++i) {
        uint32_t word = chains[i - table[1]];
        if ((word | 1) == (h | 1)) {
            auto const & sym = main.symbols[i];
            if (sym.st_shndx != SHN_UNDEF && sym.st_shndx < SHN_LORESERVE &&
                main.base + sym.st_value == reinterpret_cast<uintptr_t>(addr) &&
                std::strcmp(main.strings + sym.st_name, name) == 0)
                return &sym;
        }
        if (word & 1) return nullptr;
    }
}
#endif

static lean_external_class * g_dynlib_external_class = nullptr;
static lean_external_class * g_dynlib_symbol_external_class = nullptr;

static void dynlib_finalizer(void * h) {
    // There is no sensible way to handle errors here.
    // The same decision was made in Rust's libloading.
#ifdef LEAN_WINDOWS
    FreeLibrary(static_cast<HMODULE>(h));
#else
    dlclose(h);
#endif
}

static void noop_foreach(void * /* val */, b_obj_arg /* fn */) {
}

static void noop_finalizer(void * h) {
}

void initialize_dynlib() {
    g_dynlib_external_class = lean_register_external_class(dynlib_finalizer, noop_foreach);
    g_dynlib_symbol_external_class = lean_register_external_class(noop_finalizer, noop_foreach);
}

#ifdef LEAN_WINDOWS
static inline obj_res wrap_dynlib(HMODULE h) {
    return alloc_external(g_dynlib_external_class, h);
}
static inline HMODULE dynlib_handle(b_obj_arg dynlib) {
    return static_cast<HMODULE>(lean_get_external_data(dynlib));
}
#else
static inline obj_res wrap_dynlib(void * h) {
    return alloc_external(g_dynlib_external_class, h);
}
static inline void * dynlib_handle(b_obj_arg dynlib) {
    return lean_get_external_data(dynlib);
}
#endif

static inline obj_res wrap_symbol(void * sym) {
    return alloc_external(g_dynlib_symbol_external_class, sym);
}
static inline void * symbol_ptr(b_obj_arg sym) {
    return lean_get_external_data(sym);
}

/* Dynlib.load : System.FilePath -> IO Dynlib */
extern "C" LEAN_EXPORT obj_res lean_dynlib_load(b_obj_arg path) {
#ifdef LEAN_WINDOWS
    HMODULE h = LoadLibrary(string_cstr(path));
    if (!h) {
        return io_result_mk_error((sstream()
            << "error loading library " << string_cstr(path) << ": " << GetLastError()).str());
    }
    ir::reset_non_native_modules();
    return io_result_mk_ok(wrap_dynlib(h));
#else
    // Both dynlibs and plugins are loaded with RTLD_GLOBAL.
    // This ensures the interpreter has access to plugin definitions that are also
    // imported (e.g., an environment extension defined with builtin_initialize).
    // In either case, loading the same symbol twice (and thus e.g. running initializers
    // manipulating global `IO.Ref`s twice) should be avoided; the common module
    // should instead be factored out into a separate shared library
    void *h = dlopen(string_cstr(path), RTLD_LAZY | RTLD_GLOBAL);
    if (!h) {
        return io_result_mk_error((sstream()
            << "error loading library, " << dlerror()).str());
    }
    ir::reset_non_native_modules();
    return io_result_mk_ok(wrap_dynlib(h));
#endif
}

/* Dynlib.get? : (dynlib : Dynlib) -> String -> dynlib.Symbol */
extern "C" LEAN_EXPORT obj_res lean_dynlib_get(b_obj_arg dynlib, b_obj_arg name) {
#ifdef LEAN_WINDOWS
    auto sym = reinterpret_cast<void *>(GetProcAddress(dynlib_handle(dynlib), string_cstr(name)));
    if (sym) {
        return mk_option_some(wrap_symbol(sym));
    } else {
        return mk_option_none();
    }
#else
    // The address of a valid Linux symbol can be NULL.
    // Thus, this is the recommended way to validate a symbol.
    dlerror();
    void * sym = dlsym(dynlib_handle(dynlib), string_cstr(name));
    if (dlerror()) {
        return mk_option_none();
    } else {
        return mk_option_some(wrap_symbol(sym));
    }
#endif
}

/* Dynlib.Symbol.runAsInit : {Dynlib} -> Symbol -> IO Unit */
extern "C" LEAN_EXPORT obj_res lean_dynlib_symbol_run_as_init(b_obj_arg /* dynlib */, b_obj_arg sym) {
    auto init_fn = reinterpret_cast<object *(*)(uint8_t)>(symbol_ptr(sym));
    return init_fn(1 /* builtin */);
}
}
