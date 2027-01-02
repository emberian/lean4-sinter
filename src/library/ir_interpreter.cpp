/*
Copyright (c) 2019 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Sebastian Ullrich

A simple interpreter for evaluating λRC IR code.

Motivation
==========

Even with a JIT compiler, we still have a need for a simpler interpreter on platforms LLVM JIT does not support (i.e.
WebAssembly). Because this is mostly an edge case, we strive for simplicity instead of performance and thus reuse the
existing compiler IR instead of inventing something like a new bytecode format.

Implementation
==============

The interpreter mainly consists of a homogeneous stack of `value`s, which are either unboxed values or pointers to boxed
objects. The IR type system tells us which union member is active at any time. IR variables are mapped to stack
slots by adding the current base pointer to the variable index. Frame sizes are taken from the `DeclInfo` the IR
lowering computes for each declaration. Further stacks are used for storing join points and call
stack metadata. The interpreted IR is taken directly from the elab_environment. Whenever possible, we try to switch to native
code by checking for the mangled symbol via dlsym/GetProcAddress, which is also how we can call external functions
(which only works if the file declaring them has already been compiled). We always call the "boxed" versions of native
functions, which have a (relatively) homogeneous ABI that we can use without runtime code generation; see also
`call/lookup_symbol` below.

*/
#include <algorithm>
#include <atomic>
#include <bit>
#include <chrono>
#include <cstring>
#include <mutex>
#include <optional>
#include <utility>
#if defined(__linux__) && defined(__x86_64__)
#include <limits.h>
#include <unistd.h>
#endif
#include <cstdlib>
#include <unordered_map>
#include <string>
#include <vector>
#include <memory>
#include <shared_mutex>
#ifdef LEAN_WINDOWS
#include <windows.h>
#include <psapi.h>
#else
#include <dlfcn.h>
#endif
#include "library/ir_interpreter.h"
#include "runtime/flet.h"
#include "runtime/apply.h"
#include "runtime/interrupt.h"
#include "runtime/io.h"
#include "runtime/option_ref.h"
#include "runtime/array_ref.h"
#include "kernel/trace.h"
#include "library/constants.h"
#include "library/module.h"
#include "library/time_task.h"
#include "library/ir_types.h"
#include "library/ir_tier0.h"
#include "library/init_attribute.h"
#include "util/nat.h"
#include "util/option_declarations.h"
#include "util/name_hash_map.h"

#ifndef LEAN_DEFAULT_INTERPRETER_PREFER_NATIVE
#define LEAN_DEFAULT_INTERPRETER_PREFER_NATIVE true
#endif

namespace lean {
namespace ir {
// C++ wrappers of Lean data types

typedef object_ref lit_val;
typedef object_ref ctor_info;

type to_type(object * obj) {
    if (!is_scalar(obj)) throw exception("unsupported IRType");
    else return static_cast<type>(unbox(obj));
}
type cnstr_get_type(object_ref const & o, unsigned i) { return to_type(cnstr_get(o.raw(), i)); }

bool arg_is_irrelevant(arg const & a) { return is_scalar(a.raw()); }
var_id const & arg_var_id(arg const & a) { lean_assert(!arg_is_irrelevant(a)); return cnstr_get_ref_t<var_id>(a, 0); }

enum class lit_val_kind { Num, Str };
lit_val_kind lit_val_tag(lit_val const & l) { return static_cast<lit_val_kind>(cnstr_tag(l.raw())); }
nat const & lit_val_num(lit_val const & l) { lean_assert(lit_val_tag(l) == lit_val_kind::Num); return cnstr_get_ref_t<nat>(l, 0); }
string_ref const & lit_val_str(lit_val const & l) { lean_assert(lit_val_tag(l) == lit_val_kind::Str); return cnstr_get_ref_t<string_ref>(l, 0); }

nat const & ctor_info_tag(ctor_info const & c) { return cnstr_get_ref_t<nat>(c, 1); }
nat const & ctor_info_size(ctor_info const & c) { return cnstr_get_ref_t<nat>(c, 2); }
nat const & ctor_info_usize(ctor_info const & c) { return cnstr_get_ref_t<nat>(c, 3); }
nat const & ctor_info_ssize(ctor_info const & c) { return cnstr_get_ref_t<nat>(c, 4); }

/* Return the only Bool scalar field in an object that has `num_obj_fields` object/usize fields */
static inline bool get_bool_field(object * o, unsigned num_obj_fields) {
    return cnstr_get_uint8(o, sizeof(void*)*num_obj_fields);
}

enum class expr_kind { Ctor, Reset, Reuse, Proj, UProj, SProj, FAp, PAp, Ap, Box, Unbox, Lit, IsShared, IsTaggedPtr };
expr_kind expr_tag(expr const & e) { return static_cast<expr_kind>(cnstr_tag(e.raw())); }
ctor_info const & expr_ctor_info(expr const & e) { lean_assert(expr_tag(e) == expr_kind::Ctor); return cnstr_get_ref_t<ctor_info>(e, 0); }
array_ref<arg> const & expr_ctor_args(expr const & e) { lean_assert(expr_tag(e) == expr_kind::Ctor); return cnstr_get_ref_t<array_ref<arg>>(e, 1); }
nat const & expr_reset_num_objs(expr const & e) { lean_assert(expr_tag(e) == expr_kind::Reset); return cnstr_get_ref_t<nat>(e, 0); }
var_id const & expr_reset_obj(expr const & e) { lean_assert(expr_tag(e) == expr_kind::Reset); return cnstr_get_ref_t<var_id>(e, 1); }
var_id const & expr_reuse_obj(expr const & e) { lean_assert(expr_tag(e) == expr_kind::Reuse); return cnstr_get_ref_t<var_id>(e, 0); }
ctor_info const & expr_reuse_ctor(expr const & e) { lean_assert(expr_tag(e) == expr_kind::Reuse); return cnstr_get_ref_t<ctor_info>(e, 1); }
bool expr_reuse_update_header(expr const & e) { lean_assert(expr_tag(e) == expr_kind::Reuse); return get_bool_field(e.raw(), 3); }
array_ref<arg> const & expr_reuse_args(expr const & e) { lean_assert(expr_tag(e) == expr_kind::Reuse); return cnstr_get_ref_t<array_ref<arg>>(e, 2); }
nat const & expr_proj_idx(expr const & e) { lean_assert(expr_tag(e) == expr_kind::Proj); return cnstr_get_ref_t<nat>(e, 0); }
var_id const & expr_proj_obj(expr const & e) { lean_assert(expr_tag(e) == expr_kind::Proj); return cnstr_get_ref_t<var_id>(e, 1); }
nat const & expr_uproj_idx(expr const & e) { lean_assert(expr_tag(e) == expr_kind::UProj); return cnstr_get_ref_t<nat>(e, 0); }
var_id const & expr_uproj_obj(expr const & e) { lean_assert(expr_tag(e) == expr_kind::UProj); return cnstr_get_ref_t<var_id>(e, 1); }
nat const & expr_sproj_idx(expr const & e) { lean_assert(expr_tag(e) == expr_kind::SProj); return cnstr_get_ref_t<nat>(e, 0); }
nat const & expr_sproj_offset(expr const & e) { lean_assert(expr_tag(e) == expr_kind::SProj); return cnstr_get_ref_t<nat>(e, 1); }
var_id const & expr_sproj_obj(expr const & e) { lean_assert(expr_tag(e) == expr_kind::SProj); return cnstr_get_ref_t<var_id>(e, 2); }
fun_id const & expr_fap_fun(expr const & e) { lean_assert(expr_tag(e) == expr_kind::FAp); return cnstr_get_ref_t<fun_id>(e, 0); }
array_ref<arg> const & expr_fap_args(expr const & e) { lean_assert(expr_tag(e) == expr_kind::FAp); return cnstr_get_ref_t<array_ref<arg>>(e, 1); }
fun_id const & expr_pap_fun(expr const & e) { lean_assert(expr_tag(e) == expr_kind::PAp); return cnstr_get_ref_t<name>(e, 0); }
array_ref<arg> const & expr_pap_args(expr const & e) { lean_assert(expr_tag(e) == expr_kind::PAp); return cnstr_get_ref_t<array_ref<arg>>(e, 1); }
var_id const & expr_ap_fun(expr const & e) { lean_assert(expr_tag(e) == expr_kind::Ap); return cnstr_get_ref_t<var_id>(e, 0); }
array_ref<arg> const & expr_ap_args(expr const & e) { lean_assert(expr_tag(e) == expr_kind::Ap); return cnstr_get_ref_t<array_ref<arg>>(e, 1); }
type expr_box_type(expr const & e) { lean_assert(expr_tag(e) == expr_kind::Box); return cnstr_get_type(e, 0); }
var_id const & expr_box_obj(expr const & e) { lean_assert(expr_tag(e) == expr_kind::Box); return cnstr_get_ref_t<var_id>(e, 1); }
var_id const & expr_unbox_obj(expr const & e) { lean_assert(expr_tag(e) == expr_kind::Unbox); return cnstr_get_ref_t<var_id>(e, 0); }
lit_val const & expr_lit_val(expr const & e) { lean_assert(expr_tag(e) == expr_kind::Lit); return cnstr_get_ref_t<lit_val>(e, 0); }
var_id const & expr_is_shared_obj(expr const & e) { lean_assert(expr_tag(e) == expr_kind::IsShared); return cnstr_get_ref_t<var_id>(e, 0); }
var_id const & expr_is_tagged_ptr_obj(expr const & e) { lean_assert(expr_tag(e) == expr_kind::IsTaggedPtr); return cnstr_get_ref_t<var_id>(e, 0); }

typedef object_ref param;
var_id const & param_var(param const & p) { return cnstr_get_ref_t<var_id>(p, 0); }
bool param_borrow(param const & p) { return get_bool_field(p.raw(), 2); }
type param_type(param const & p) { return cnstr_get_type(p, 1); }

typedef object_ref alt_core;
enum class alt_core_kind { Ctor, Default };
alt_core_kind alt_core_tag(alt_core const & a) { return static_cast<alt_core_kind>(cnstr_tag(a.raw())); }
ctor_info const & alt_core_ctor_info(alt_core const & a) { lean_assert(alt_core_tag(a) == alt_core_kind::Ctor); return cnstr_get_ref_t<ctor_info>(a, 0); }
fn_body const & alt_core_ctor_cont(alt_core const & a) { lean_assert(alt_core_tag(a) == alt_core_kind::Ctor); return cnstr_get_ref_t<fn_body>(a, 1); }
fn_body const & alt_core_default_cont(alt_core const & a) { lean_assert(alt_core_tag(a) == alt_core_kind::Default); return cnstr_get_ref_t<fn_body>(a, 0); }

enum class fn_body_kind { VDecl, JDecl, Set, SetTag, USet, SSet, Inc, Dec, Del, Case, Ret, Jmp, Unreachable };
fn_body_kind fn_body_tag(fn_body const & a) { return is_scalar(a.raw()) ? static_cast<fn_body_kind>(unbox(a.raw())) : static_cast<fn_body_kind>(cnstr_tag(a.raw())); }
var_id const & fn_body_vdecl_var(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::VDecl); return cnstr_get_ref_t<var_id>(b, 0); }
type fn_body_vdecl_type(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::VDecl); return cnstr_get_type(b, 1); }
expr const & fn_body_vdecl_expr(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::VDecl); return cnstr_get_ref_t<expr>(b, 2); }
fn_body const & fn_body_vdecl_cont(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::VDecl); return cnstr_get_ref_t<fn_body>(b, 3); }
jp_id const & fn_body_jdecl_id(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::JDecl); return cnstr_get_ref_t<jp_id>(b, 0); }
array_ref<param> const & fn_body_jdecl_params(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::JDecl); return cnstr_get_ref_t<array_ref<param>>(b, 1); }
fn_body const & fn_body_jdecl_body(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::JDecl); return cnstr_get_ref_t<fn_body>(b, 2); }
fn_body const & fn_body_jdecl_cont(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::JDecl); return cnstr_get_ref_t<fn_body>(b, 3); }
var_id const & fn_body_set_var(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::Set); return cnstr_get_ref_t<var_id>(b, 0); }
nat const & fn_body_set_idx(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::Set); return cnstr_get_ref_t<nat>(b, 1); }
arg const & fn_body_set_arg(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::Set); return cnstr_get_ref_t<arg>(b, 2); }
fn_body const & fn_body_set_cont(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::Set); return cnstr_get_ref_t<fn_body>(b, 3); }
var_id const & fn_body_set_tag_var(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::SetTag); return cnstr_get_ref_t<var_id>(b, 0); }
nat const & fn_body_set_tag_cidx(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::SetTag); return cnstr_get_ref_t<nat>(b, 1); }
fn_body const & fn_body_set_tag_cont(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::SetTag); return cnstr_get_ref_t<fn_body>(b, 2); }
var_id const & fn_body_uset_target(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::USet); return cnstr_get_ref_t<var_id>(b, 0); }
nat const & fn_body_uset_idx(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::USet); return cnstr_get_ref_t<nat>(b, 1); }
var_id const & fn_body_uset_source(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::USet); return cnstr_get_ref_t<var_id>(b, 2); }
fn_body const & fn_body_uset_cont(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::USet); return cnstr_get_ref_t<fn_body>(b, 3); }
var_id const & fn_body_sset_target(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::SSet); return cnstr_get_ref_t<var_id>(b, 0); }
nat const & fn_body_sset_idx(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::SSet); return cnstr_get_ref_t<nat>(b, 1); }
nat const & fn_body_sset_offset(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::SSet); return cnstr_get_ref_t<nat>(b, 2); }
var_id const & fn_body_sset_source(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::SSet); return cnstr_get_ref_t<var_id>(b, 3); }
type fn_body_sset_type(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::SSet); return cnstr_get_type(b, 4); }
fn_body const & fn_body_sset_cont(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::SSet); return cnstr_get_ref_t<fn_body>(b, 5); }
var_id const & fn_body_inc_var(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::Inc); return cnstr_get_ref_t<var_id>(b, 0); }
nat const & fn_body_inc_val(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::Inc); return cnstr_get_ref_t<nat>(b, 1); }
fn_body const & fn_body_inc_cont(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::Inc); return cnstr_get_ref_t<fn_body>(b, 2); }
var_id const & fn_body_dec_var(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::Dec); return cnstr_get_ref_t<var_id>(b, 0); }
nat const & fn_body_dec_val(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::Dec); return cnstr_get_ref_t<nat>(b, 1); }
fn_body const & fn_body_dec_cont(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::Dec); return cnstr_get_ref_t<fn_body>(b, 2); }
var_id const & fn_body_del_var(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::Del); return cnstr_get_ref_t<var_id>(b, 0); }
fn_body const & fn_body_del_cont(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::Del); return cnstr_get_ref_t<fn_body>(b, 1); }
var_id const & fn_body_case_var(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::Case); return cnstr_get_ref_t<var_id>(b, 1); }
type fn_body_case_var_type(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::Case); return cnstr_get_type(b, 2); }
array_ref<alt_core> const & fn_body_case_alts(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::Case); return cnstr_get_ref_t<array_ref<alt_core>>(b, 3); }
arg const & fn_body_ret_arg(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::Ret); return cnstr_get_ref_t<arg>(b, 0); }
jp_id const & fn_body_jmp_jp(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::Jmp); return cnstr_get_ref_t<jp_id>(b, 0); }
array_ref<arg> const & fn_body_jmp_args(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::Jmp); return cnstr_get_ref_t<array_ref<arg>>(b, 1); }

typedef object_ref decl;
enum class decl_kind { Fun, Extern };
decl_kind decl_tag(decl const & a) { return is_scalar(a.raw()) ? static_cast<decl_kind>(unbox(a.raw())) : static_cast<decl_kind>(cnstr_tag(a.raw())); }
fun_id const & decl_fun_id(decl const & b) { return cnstr_get_ref_t<fun_id>(b, 0); }
array_ref<param> const & decl_params(decl const & b) { return cnstr_get_ref_t<array_ref<param>>(b, 1); }
type decl_type(decl const & b) { return cnstr_get_type(b, 2); }
fn_body const & decl_fun_body(decl const & b) {
    if (decl_tag(b) != decl_kind::Fun) {
        throw exception(sstream() << "(interpreter) IR of declaration '" << decl_fun_id(b) << "' not available; this may point to a missing `meta` check in a metaprogram");
    }
    return cnstr_get_ref_t<fn_body>(b, 3);
}
object_ref const & decl_info(decl const & b) { lean_assert(decl_tag(b) == decl_kind::Fun); return cnstr_get_ref_t<object_ref>(b, 4); }
nat const & decl_max_jp(decl const & b) { return cnstr_get_ref_t<nat>(decl_info(b), 1); }
nat const & decl_max_var(decl const & b) { return cnstr_get_ref_t<nat>(decl_info(b), 2); }

// Name.quickLt orders by the full hash first. Cache only an ordinal,
// never a pointer into a compacted region. A collision (or duplicate)
// takes the ordinary Lean search, preserving its choice among equals.
extern "C" LEAN_EXPORT size_t lean_ir_decl_index_hint(b_obj_arg decls, b_obj_arg n) {
    static constexpr size_t capacity = 4096;
    static thread_local uint32_t indices[capacity]{};
    size_t size = lean_array_size(decls);
    uint64_t hash = lean_name_hash(n);
    auto hash_at = [&](size_t i) {
        return lean_name_hash(lean_ctor_get(lean_array_uget_borrowed(decls, i), 0));
    };
    auto & hint = indices[hash & (capacity - 1)];
    size_t i = hint;
    if (i >= size || hash_at(i) != hash) {
        size_t lo = 0, hi = size;
        while (lo < hi) {
            size_t mid = lo + (hi - lo) / 2;
            if (hash_at(mid) < hash) lo = mid + 1;
            else hi = mid;
        }
        i = lo;
        if (i == size || hash_at(i) != hash) return size;
        hint = static_cast<uint32_t>(i);
    }
    if ((i && hash_at(i - 1) == hash) || (i + 1 < size && hash_at(i + 1) == hash))
        return size;
    return i;
}

extern "C" object * lean_ir_find_env_decl(object * env, object * n);
option_ref<decl> find_ir_decl(elab_environment const & env, name const & n) {
    return option_ref<decl>(lean_ir_find_env_decl(env.to_obj_arg(), n.to_obj_arg()));
}

extern "C" object * lean_ir_find_env_decl_boxed(object * env, object * n);
option_ref<decl> find_ir_decl_boxed(elab_environment const & env, name const & n) {
    return option_ref<decl>(lean_ir_find_env_decl_boxed(env.to_obj_arg(), n.to_obj_arg()));
}

extern "C" double lean_float_of_nat(lean_obj_arg a);
extern "C" float lean_float32_of_nat(lean_obj_arg a);

static name * g_interpreter_prefer_native = nullptr;
DEBUG_CODE(static name * g_interpreter_step = nullptr;)
DEBUG_CODE(static name * g_interpreter_call = nullptr;)

// constants (lacking native declarations) initialized by `lean_run_init`
// We can assume this variable is never written to and read from in parallel; see `enableInitializersExecution`.
static name_hash_map<object *> * g_init_globals;

// reuse the compiler's name mangling to compute native symbol names
/* getSymbolStem (env : Environment) (fn : Name) :  String */
extern "C" obj_res lean_get_symbol_stem(obj_arg env, obj_arg fn);
string_ref get_symbol_stem(elab_environment const & env, name const & fn) {
    return string_ref(lean_get_symbol_stem(env.to_obj_arg(), fn.to_obj_arg()));
}

extern "C" obj_res lean_mk_mangled_boxed_name(obj_arg str);

string_ref mk_mangled_boxed_name(string_ref const & str) {
    return string_ref(lean_mk_mangled_boxed_name(str.to_obj_arg()));
}

extern "C" object * lean_ir_format_fn_body_head(object * b);
std::string format_fn_body_head(fn_body const & b) {
    object_ref s(lean_ir_format_fn_body_head(b.to_obj_arg()));
    return string_to_std(s.raw());
}

static bool type_is_scalar(type t) {
    return t != type::Object && t != type::Tagged && t != type::TObject && t != type::Irrelevant
            && t != type::Void;
}

extern "C" object* lean_get_regular_init_fn_name_for(object* env, object* fn);
optional<name> get_regular_init_fn_name_for(elab_environment const & env, name const & n) {
    return to_optional<name>(lean_get_regular_init_fn_name_for(env.to_obj_arg(), n.to_obj_arg()));
}

extern "C" object* lean_get_export_name_for(object* env, object* fn);
optional<name> get_export_name_for(elab_environment const & env, name const & n) {
    return to_optional<name>(lean_get_export_name_for(env.to_obj_arg(), n.to_obj_arg()));
}

/** \brief Value stored in an interpreter variable slot */
union value {
    // NOTE: the IR type system guarantees that we always access the active union member
    uint64   m_num; // big enough for any unboxed integral type
    static_assert(sizeof(size_t) <= sizeof(uint64), "uint64 should be the largest unboxed type"); // NOLINT
    double   m_float;
    float    m_float32;
    object * m_obj;

    value() {}
    // too convenient to make explicit
    value(uint64 num): m_num(num) {}
    value(object * o): m_obj(o) {}

    // would overlap with `value(uint64)` as a constructor
    static value from_float(double f) {
        value v;
        v.m_float = f;
        return v;
    }

    static value from_float32(float f) {
        value v(uint64(0));
        v.m_float32 = f;
        return v;
    }
};

object * box_t(value v, type t) {
    switch (t) {
    case type::Float:   return box_float(v.m_float);
    case type::Float32: return box_float32(v.m_float32);
    case type::UInt8:   return box(v.m_num);
    case type::UInt16:  return box(v.m_num);
    case type::UInt32:  return box_uint32(v.m_num);
    case type::UInt64:  return box_uint64(v.m_num);
    case type::USize:   return box_size_t(v.m_num);
    case type::Object:
    case type::Tagged:
    case type::TObject:
    case type::Irrelevant:
    case type::Void:
        return v.m_obj;
    case type::Struct:
    case type::Union:
        throw exception("not implemented yet");
    }
    lean_unreachable();
}

value unbox_t(object * o, type t) {
    switch (t) {
    case type::Float:   return value::from_float(unbox_float(o));
    case type::Float32: return value::from_float32(unbox_float32(o));
    case type::UInt8:   return unbox(o);
    case type::UInt16:  return unbox(o);
    case type::UInt32:  return unbox_uint32(o);
    case type::UInt64:  return unbox_uint64(o);
    case type::USize:   return unbox_size_t(o);
    case type::Irrelevant:
    case type::Void:
    case type::Object:
    case type::Tagged:
    case type::TObject:
        break;
    case type::Struct:
    case type::Union:
        throw exception("not implemented yet");
    }
    lean_unreachable();
}

/** \pre Very simple debug output of arbitrary values, should be extended. */
void print_value(tout & ios, value const & v, type t) {
    if (t == type::Float) {
        ios << v.m_float;
    } else if (t == type::Float32) {
        ios << v.m_float32;
    } else if (type_is_scalar(t)) {
        ios << v.m_num;
    } else {
        if (is_scalar(v.m_obj)) {
            ios << unbox(v.m_obj);
        } else if (v.m_obj == nullptr) {
            ios << "0x0"; // confusingly printed as "0" by the default operator<<
        } else {
            // merely following the trace of object addresses is surprisingly helpful for debugging
            ios << v.m_obj;
        }
    }
}

void print_value(tout const & ios, value const & v, type t) {
  return print_value(const_cast<tout &>(ios), v, t);
}

void * lookup_symbol_in_cur_exe(char const * sym) {
#ifdef LEAN_WINDOWS
    std::vector<HMODULE> hmods(128);
    DWORD bytes_needed;
    lean_always_assert(EnumProcessModules(GetCurrentProcess(), &hmods[0], hmods.size() * sizeof(HMODULE), &bytes_needed));
    unsigned num_mods = bytes_needed / sizeof(HMODULE);
    if (num_mods > hmods.size()) {
        hmods.resize(num_mods);
        lean_always_assert(EnumProcessModules(GetCurrentProcess(), &hmods[0], hmods.size() * sizeof(HMODULE), &bytes_needed));
    } else {
        hmods.resize(num_mods);
    }
    for (HMODULE hmod : hmods) {
        void * addr = reinterpret_cast<void *>(GetProcAddress(hmod, sym));
        if (addr) {
            return addr;
        }
    }
    return nullptr;
#else
    return dlsym(RTLD_DEFAULT, sym);
#endif
}

class interpreter;
LEAN_THREAD_PTR(interpreter, g_interpreter);

/* `extern` scalar and array primitives that `call` evaluates in place, with the `lean.h` function
   that implements them natively, instead of calling their boxed wrappers, which box scalar
   arguments and results on the heap. */
enum class prim_kind : uint8_t {
    none,
    nat_add, nat_sub, nat_mul, nat_dec_eq, nat_dec_lt, nat_dec_le, string_dec_eq,
    usize_add, usize_sub, usize_mul, usize_div, usize_mod, usize_land, usize_lor, usize_xor,
    usize_shift_left, usize_shift_right, usize_dec_eq, usize_dec_lt, usize_dec_le,
    usize_of_nat, usize_to_nat, usize_to_uint64,
    uint64_add, uint64_sub, uint64_mul, uint64_div, uint64_mod, uint64_land, uint64_lor, uint64_xor,
    uint64_shift_left, uint64_shift_right, uint64_dec_eq, uint64_dec_lt, uint64_dec_le,
    uint64_to_usize,
    array_uget, array_uget_borrowed, array_uset, array_usize, array_size,
    array_fget, array_fget_borrowed, array_get, array_get_borrowed,
    int_dec_eq, int_dec_lt, int_dec_le, int_add, int_sub, int_mul
};

static constexpr struct { char const * m_prefix; char const * m_fn; prim_kind m_kind; } g_prims[] = {
    {"Nat", "add", prim_kind::nat_add},
    {"Nat", "sub", prim_kind::nat_sub},
    {"Nat", "mul", prim_kind::nat_mul},
    {"Nat", "decEq", prim_kind::nat_dec_eq},
    {"Nat", "beq", prim_kind::nat_dec_eq},
    {"Nat", "decLt", prim_kind::nat_dec_lt},
    {"Nat", "decLe", prim_kind::nat_dec_le},
    {"String", "decEq", prim_kind::string_dec_eq},
    {"Array", "size", prim_kind::array_size},
    {"Array", "getInternal", prim_kind::array_fget},
    {"Array", "getInternalBorrowed", prim_kind::array_fget_borrowed},
    {"Array", "get!Internal", prim_kind::array_get},
    {"Array", "get!InternalBorrowed", prim_kind::array_get_borrowed},
    {"Int", "decEq", prim_kind::int_dec_eq},
    {"Int", "decLt", prim_kind::int_dec_lt},
    {"Int", "decLe", prim_kind::int_dec_le},
    {"Int", "add", prim_kind::int_add},
    {"Int", "sub", prim_kind::int_sub},
    {"Int", "mul", prim_kind::int_mul},
    {"USize", "add", prim_kind::usize_add},
    {"USize", "sub", prim_kind::usize_sub},
    {"USize", "mul", prim_kind::usize_mul},
    {"USize", "div", prim_kind::usize_div},
    {"USize", "mod", prim_kind::usize_mod},
    {"USize", "land", prim_kind::usize_land},
    {"USize", "lor", prim_kind::usize_lor},
    {"USize", "xor", prim_kind::usize_xor},
    {"USize", "shiftLeft", prim_kind::usize_shift_left},
    {"USize", "shiftRight", prim_kind::usize_shift_right},
    {"USize", "decEq", prim_kind::usize_dec_eq},
    {"USize", "decLt", prim_kind::usize_dec_lt},
    {"USize", "decLe", prim_kind::usize_dec_le},
    {"USize", "ofNat", prim_kind::usize_of_nat},
    {"USize", "toNat", prim_kind::usize_to_nat},
    {"USize", "toUInt64", prim_kind::usize_to_uint64},
    {"UInt64", "add", prim_kind::uint64_add},
    {"UInt64", "sub", prim_kind::uint64_sub},
    {"UInt64", "mul", prim_kind::uint64_mul},
    {"UInt64", "div", prim_kind::uint64_div},
    {"UInt64", "mod", prim_kind::uint64_mod},
    {"UInt64", "land", prim_kind::uint64_land},
    {"UInt64", "lor", prim_kind::uint64_lor},
    {"UInt64", "xor", prim_kind::uint64_xor},
    {"UInt64", "shiftLeft", prim_kind::uint64_shift_left},
    {"UInt64", "shiftRight", prim_kind::uint64_shift_right},
    {"UInt64", "decEq", prim_kind::uint64_dec_eq},
    {"UInt64", "decLt", prim_kind::uint64_dec_lt},
    {"UInt64", "decLe", prim_kind::uint64_dec_le},
    {"UInt64", "toUSize", prim_kind::uint64_to_usize},
    {"Array", "uget", prim_kind::array_uget},
    {"Array", "ugetBorrowed", prim_kind::array_uget_borrowed},
    {"Array", "uset", prim_kind::array_uset},
    {"Array", "usize", prim_kind::array_usize}
};

static prim_kind find_prim(name const & fn) {
    if (!fn.is_string() || !fn.get_prefix().is_string() || !fn.get_prefix().is_atomic())
        return prim_kind::none;
    char const * prefix = fn.get_prefix().get_string().data();
    char const * s = fn.get_string().data();
    for (auto const & p : g_prims)
        if (strcmp(p.m_prefix, prefix) == 0 && strcmp(p.m_fn, s) == 0)
            return p.m_kind;
    return prim_kind::none;
}

struct native_symbol_cache_entry {
    // symbol address; `nullptr` if function does not have native code
    void * m_addr;
    // true iff we chose the boxed version of a function where the IR uses the unboxed version
    bool m_boxed;
    prim_kind m_prim = prim_kind::none;
};

// Caches native symbol lookup successes _and_ failures; we assume no native code is loaded or
// unloaded after the interpreter is first invoked, so this can be a global cache.
name_hash_map<native_symbol_cache_entry> * g_native_symbol_cache;
// Imported modules without native code, recorded by `runInitAttrs` and reset when a dynamic library
// is loaded; guarded by the same mutex.
name_hash_map<bool> * g_non_native_modules;
std::shared_mutex * g_native_symbol_cache_mutex;

/* getImportedDeclModule (env : Environment) (declName : Name) : Name */
extern "C" obj_res lean_get_imported_decl_module(obj_arg env, obj_arg fn);

/* A copy of `n` that is not part of a region which may be unmapped while the tables above still hold it. */
static name table_key(name const & n) {
    if (n.is_anonymous() || !has_freeable_regions()) return n;
    name p = table_key(n.get_prefix());
    if (n.is_string()) return name(p, string_ref(n.get_string().to_std_string()));
    nat const & i = n.get_numeral();
    return name(p, i.is_small() ? i : nat(i.to_mpz()));
}

/* markNonNativeModule (mod : @& Name) : BaseIO Unit */
extern "C" LEAN_EXPORT obj_res lean_mark_non_native_module(b_obj_arg mod) {
    std::unique_lock<std::shared_mutex> lock(*g_native_symbol_cache_mutex);
    g_non_native_modules->insert({table_key(TO_REF(name, mod)), true});
    return box(0);
}

void reset_non_native_modules() {
    std::unique_lock<std::shared_mutex> lock(*g_native_symbol_cache_mutex);
    g_non_native_modules->clear();
}

// A plugin registers only after its Lean initializers succeed. Lean pins plugins for
// process lifetime. Both interfaces borrow an IR.Decl and return a boxed target.
// The provider must pin code reachable from closures that escape the interpreter.
struct sinter_meta_api_v1 {
    void * (*create)();
    void * (*compile)(void *, b_obj_arg);
    void (*destroy)(void *);
};
struct sinter_meta_api_v2 {
    sinter_meta_api_v1 boxed;
    void * (*compile_pair)(void *, b_obj_arg, void ** raw);
};
static std::atomic<sinter_meta_api_v1 const *> g_sinter_meta_v1{nullptr};
static std::atomic<sinter_meta_api_v2 const *> g_sinter_meta{nullptr};

extern "C" LEAN_EXPORT void lean_register_sinter_meta_v1(sinter_meta_api_v1 const * api) {
    if (api && api->create && api->compile && api->destroy)
        g_sinter_meta_v1.store(api, std::memory_order_release);
}

extern "C" LEAN_EXPORT void lean_register_sinter_meta_v2(sinter_meta_api_v2 const * api) {
    if (api && api->boxed.create && api->compile_pair && api->boxed.destroy)
        g_sinter_meta.store(api, std::memory_order_release);
}

// A missing provider is an ordinary interpreter-only installation. Never
// search the working directory. Keep successful loads pinned like Lean plugins.
static thread_local bool g_loading_sinter = false;

static void load_sinter_meta() {
#if defined(__linux__) && defined(__x86_64__)
    if (g_sinter_meta.load(std::memory_order_acquire) ||
        g_sinter_meta_v1.load(std::memory_order_acquire)) return;
    flet<bool> guard(g_loading_sinter, true);
    static std::once_flag once;
    std::call_once(once, [] {
        std::string path;
        if (auto lib = std::getenv("LEAN_SINTER_META_LIB")) {
            if (!*lib) return;
            path = lib;
        } else {
            char exe[PATH_MAX];
            ssize_t n = readlink("/proc/self/exe", exe, sizeof(exe));
            if (n <= 0 || n >= static_cast<ssize_t>(sizeof(exe))) return;
            path.assign(exe, n);
            path.resize(path.rfind('/') + 1);
            path += "../lib/lean/libsinter_meta_jit.so";
        }
        void * handle = dlopen(path.c_str(), RTLD_NOW | RTLD_LOCAL);
        if (!handle) return;
        auto init = reinterpret_cast<object * (*)(uint8_t)>(
            dlsym(handle, "initialize_sinter_meta_jit"));
        if (!init) { dlclose(handle); return; }
        object * result = init(1);
        dec(result); // Only successful initialization registers a provider.
    });
#endif
}

// Each supported IR slot is one integer-class word. Read its representation
// without inspecting an inactive union member. RDI is the unused arena table.
// All arguments are copied before the call, which may reenter the interpreter.
template<size_t> using sinter_word = uint64;
template<size_t... I>
static uint64 call_sinter_raw(void * target, value const * args, std::index_sequence<I...>) {
    using fn = uint64 (*)(void *, sinter_word<I>...);
    return reinterpret_cast<fn>(target)(nullptr, std::bit_cast<uint64>(args[I])...);
}

template<size_t N>
static uint64 sinter_call(void * target, value const * args) {
    return call_sinter_raw(target, args, std::make_index_sequence<N>{});
}

// Retire the provider's IR table before unmapping a region. Its executable
// pages and literal copies have independent lifetimes. An interpreter
// in another environment can still be executing code from the same arena.
struct sinter_meta_api_v3 {
    sinter_meta_api_v2 pair;
    obj_res (*pin)(void *);
};
static std::atomic<sinter_meta_api_v3 const *> g_sinter_shared{nullptr};

extern "C" LEAN_EXPORT void lean_register_sinter_meta_v3(sinter_meta_api_v3 const * api) {
    if (api && api->pin && api->pair.boxed.create && api->pair.compile_pair && api->pair.boxed.destroy) {
        g_sinter_shared.store(api, std::memory_order_release);
        lean_register_sinter_meta_v2(&api->pair);
    }
}

struct sinter_meta_cache {
    static constexpr unsigned direct = 4, transitive = 24, sustained = 1024;
    static constexpr unsigned max_frame = 256, max_threshold = max_frame * max_frame;
    enum : unsigned { compiling = max_threshold + 1, declined, retry, ready, legacy };
    struct entry {
        object * m_key;
        bool m_shared;
        bool m_scalar;
        unsigned m_broad_threshold = sustained;
        std::atomic<unsigned> m_state{0};
        void * m_addr = nullptr;
        void * m_raw = nullptr;
#ifdef LEAN_IR_TIER0
        // Baseline code, independent of the optimizing provider's state.
        enum : uint8_t { t0_new, t0_seen, t0_busy, t0_ready, t0_none };
        std::atomic<uint8_t> m_tier0{t0_new};
        void * m_tier0_code = nullptr;
#endif

        entry(decl const & d, bool shared) : m_key(d.raw()), m_shared(shared), m_scalar(false) {
            if (!shared) {
                inc(m_key);
            } else {
                auto const & ps = decl_params(d);
                // Large frames often come from branching generated helpers.
                // Give the allocator and replay work time to pay for itself.
                unsigned slots = std::min<size_t>(decl_max_var(d).get_small_value(), max_frame);
                m_broad_threshold = std::max(sustained, slots * slots);
                m_scalar = ps.size() && std::all_of(ps.begin(), ps.end(), [](auto const & p) {
                    return type_is_scalar(param_type(p));
                });
            }
        }
        ~entry() { if (!m_shared) dec(m_key); }
        decl const & ir() const { return TO_REF(decl, m_key); }
        bool pending() const { return m_state.load(std::memory_order_relaxed) != declined; }
    };

    std::unordered_map<object *, entry> m_entries;
    std::mutex m_mutex;
    std::atomic<bool> m_broad{false};
    std::atomic<bool> m_retired{false};
    std::atomic<unsigned> m_work{0};
    sinter_meta_api_v1 const * m_api = nullptr;
    sinter_meta_api_v2 const * m_v2 = nullptr;
    void * m_context = nullptr;
    object * m_pin = nullptr;
    bool m_attempted = false;

    ~sinter_meta_cache() {
        if (m_context) m_api->destroy(m_context);
        if (m_pin) dec(m_pin);
    }

    void retire() {
        std::lock_guard<std::mutex> guard(m_mutex);
        m_retired.store(true, std::memory_order_release);
        if (m_context) {
            m_api->destroy(m_context);
            m_context = nullptr;
        }
    }

    entry * lookup(decl const & d, bool shared) {
        auto it = m_entries.find(d.raw());
        if (it != m_entries.end()) return &it->second;
        if (m_entries.size() >= 8192) return nullptr;
        if (shared && m_entries.size() == 64) m_broad.store(true, std::memory_order_relaxed);
        return &m_entries.try_emplace(d.raw(), d, shared).first->second;
    }

    unsigned compile(entry & e) {
        // An initializer can reenter through the current interpreter too.
        if (g_loading_sinter) return retry;
        load_sinter_meta();
        std::unique_lock<std::mutex> guard(m_mutex, std::defer_lock);
        if (e.m_shared) {
            guard.lock();
            if (m_retired.load(std::memory_order_relaxed)) return declined;
        }
        if (!m_attempted) {
            auto shared = g_sinter_shared.load(std::memory_order_acquire);
            m_v2 = g_sinter_meta.load(std::memory_order_acquire);
            m_api = m_v2 ? &m_v2->boxed : g_sinter_meta_v1.load(std::memory_order_acquire);
            // Older providers cannot pin pages independently of their IR.
            if (e.m_shared && m_api && (!shared || m_v2 != &shared->pair)) return legacy;
            m_attempted = true;
            if (m_api) m_context = m_api->create();
            if (m_context && e.m_shared) m_pin = shared->pin(m_context);
        }
        if (!m_context) return declined;
        e.m_addr = m_v2 ? m_v2->compile_pair(m_context, e.m_key, &e.m_raw)
                        : m_api->compile(m_context, e.m_key);
        return e.m_addr ? ready : declined;
    }
};

static std::mutex g_sinter_mutex;
static std::shared_ptr<sinter_meta_cache> g_sinter_cache;

void reset_sinter_meta() {
    std::lock_guard<std::mutex> guard(g_sinter_mutex);
    if (g_sinter_cache) {
        g_sinter_cache->retire();
        g_sinter_cache.reset();
    }
}

// Threads keep only weak references between interpreters. An expired or
// retired generation invalidates all pointer keys, even after address reuse.
struct sinter_thread_cache {
    using entry = sinter_meta_cache::entry;
    std::weak_ptr<sinter_meta_cache> m_generation;
    static constexpr size_t capacity = 2048;
    entry * m_slots[capacity]{};

    std::shared_ptr<sinter_meta_cache> acquire() {
        auto cache = m_generation.lock();
        if (!cache || cache->m_retired.load(std::memory_order_acquire)) {
            std::lock_guard<std::mutex> guard(g_sinter_mutex);
            if (!g_sinter_cache) g_sinter_cache = std::make_shared<sinter_meta_cache>();
            cache = g_sinter_cache;
            m_generation = cache;
            std::fill_n(m_slots, capacity, nullptr);
        }
        return cache;
    }

    entry * lookup(sinter_meta_cache & cache, decl const & d) {
        // This thread fills its slots from a newer generation only once `cache` is retired.
        if (cache.m_retired.load(std::memory_order_acquire)) return nullptr;
        auto & slot = m_slots[(reinterpret_cast<size_t>(d.raw()) >> 3) & (capacity - 1)];
        if (slot && slot->m_key == d.raw()) return slot;
        std::lock_guard<std::mutex> guard(cache.m_mutex);
        return slot = cache.lookup(d, true);
    }
};

static thread_local sinter_thread_cache g_sinter_thread;

// Lean.Environment.imports returns the direct imports of this elaboration.
extern "C" obj_res l_Lean_Environment_imports___boxed(obj_arg env);

struct sinter_env_config {
    bool m_disabled;
    bool m_override;
    char const * m_trace;
    bool m_tier0;

    static sinter_env_config const & get() {
        static sinter_env_config cfg = [] {
            auto disabled = std::getenv("LEAN_SINTER_DISABLE");
            auto tier0 = std::getenv("LEAN_IR_TIER0");
            return sinter_env_config{
                disabled && std::strcmp(disabled, "1") == 0,
                std::getenv("LEAN_SINTER_META_LIB") != nullptr,
                std::getenv("SINTER_META_TRACE"),
                !tier0 || std::strcmp(tier0, "off") != 0
            };
        }();
        return cfg;
    }
};

static bool sinter_entry(elab_environment const & env, name const & fn) {
    if (sinter_env_config::get().m_override) return true;
    name mod(lean_get_imported_decl_module(env.to_obj_arg(), fn.to_obj_arg()));
    if (mod.is_anonymous()) return true;
    array_ref<object_ref> imports(l_Lean_Environment_imports___boxed(env.to_obj_arg()));
    for (auto const & i : imports)
        if (cnstr_get_ref_t<name>(i, 0) == mod) return true;
    return false;
}

extern "C" uint8_t l_Lean_initializing();

// Import extensions and command linters run on every file. Their traversal
// counts describe the size of dependencies and syntax, not metaprogram use.
static bool sinter_background(name const & fn) {
    if (l_Lean_initializing()) return true;
    for (auto * n = &fn; !n->is_anonymous(); n = &n->get_prefix()) {
        if (!n->is_string()) continue;
        auto part = n->get_string().data();
        if (!std::strcmp(part, "initFn") || !std::strcmp(part, "Linter") ||
            !std::strcmp(part, "TacticAnalysis")) return true;
    }
    return false;
}

struct sinter_dispatch {
    using cache = sinter_meta_cache;
    using entry = cache::entry;
    elab_environment const & m_env;
    name m_entry_fn;
    unsigned m_threshold = 0; // lazily resolved on first persistent lookup
    unsigned m_work = 0;
    bool m_override;
    bool m_automatic;
    char const * m_trace;
    // Inline tiny warmup table avoids heap unordered_map allocation on every
    // tactic entry; only used while m_automatic && direct before first launch.
    static constexpr size_t inline_warmup_cap = 16;
    struct warmup_slot { entry * m_key = nullptr; unsigned m_count = 0; };
    warmup_slot m_warmup_inline[inline_warmup_cap]{};
    std::unique_ptr<std::unordered_map<entry *, unsigned>> m_warmup_overflow;
    // The generation of the first shared lookup, for the lifetime of the interpreter: its frames, symbols
    // and counters point to entries, and its stack can contain code pinned by it. Once retired, it
    // serves the entries already found but no new ones.
    std::shared_ptr<cache> m_shared;
    std::unique_ptr<cache> m_local;
    std::unique_ptr<std::unordered_map<entry *, size_t>> m_hits;

    unsigned resolve_threshold() {
        if (!m_threshold)
            m_threshold = sinter_entry(m_env, m_entry_fn) ? cache::direct : cache::transitive;
        return m_threshold;
    }

    unsigned bump_warmup(entry * e) {
        for (auto & s : m_warmup_inline) {
            if (s.m_key == e) return ++s.m_count;
            if (!s.m_key) { s.m_key = e; return s.m_count = 1; }
        }
        if (!m_warmup_overflow) m_warmup_overflow = std::make_unique<std::unordered_map<entry *, unsigned>>();
        return ++(*m_warmup_overflow)[e];
    }

    unsigned get_warmup(entry * e) const {
        for (auto const & s : m_warmup_inline) {
            if (s.m_key == e) return s.m_count;
            if (!s.m_key) return 0;
        }
        if (m_warmup_overflow) {
            auto it = m_warmup_overflow->find(e);
            if (it != m_warmup_overflow->end()) return it->second;
        }
        return 0;
    }

    void record_hit(entry & e, size_t delta) {
        if (!m_hits) m_hits = std::make_unique<std::unordered_map<entry *, size_t>>();
        (*m_hits)[&e] += delta;
    }

    // Short callbacks can make helper functions hot across many unrelated
    // commands. Launch for tight scalar workers, a hot direct call within
    // one interpreter, or sustained work. After launch only heat matters.
    bool can_start(entry & e) {
        if (!m_automatic || !e.m_shared) return true;
        if (m_work >= cache::sustained || m_shared->m_work.load(std::memory_order_relaxed) >= 4 * cache::sustained ||
            g_sinter_meta.load(std::memory_order_acquire) || g_sinter_meta_v1.load(std::memory_order_acquire)) {
            m_automatic = false;
            return true;
        }
        if (resolve_threshold() == cache::direct && get_warmup(&e) >= cache::direct) return true;
        return e.m_scalar;
    }

    sinter_dispatch(elab_environment const & env, name const & fn, sinter_env_config const & cfg)
        : m_env(env), m_entry_fn(fn), m_override(cfg.m_override),
          m_automatic(!cfg.m_override &&
                      !g_sinter_meta.load(std::memory_order_acquire) &&
                      !g_sinter_meta_v1.load(std::memory_order_acquire)),
          m_trace(cfg.m_trace) {}

    ~sinter_dispatch() {
        // Amortize the shared work counter across short-lived interpreters.
        if (m_automatic && m_work && m_shared) m_shared->m_work.fetch_add(m_work, std::memory_order_relaxed);
        if (m_hits) {
            for (auto const & [e, hits] : *m_hits) {
                sstream msg;
                msg << "[sinter-meta] " << decl_fun_id(e->ir())
                    << (hits ? " native" : " fallback") << " hits=" << hits;
                if (hits && e->m_raw && std::strcmp(m_trace, "abi") == 0)
                    msg << " raw arity=" << decl_params(e->ir()).size();
                fprintf(stderr, "%s\n", msg.str().c_str());
            }
        }
    }

    entry * local(decl const & d) {
        if (!m_local) m_local = std::make_unique<cache>();
        return m_local->lookup(d, false);
    }

    entry * lookup(decl const & d) {
        auto arity = decl_params(d).size();
        // Constant loads alone should not start discovery or inflate the
        // shared work counter on short imports. Hot callers link them too.
        if (arity > 16 || (!arity && m_automatic)) return nullptr;
        if (!lean_is_persistent(d.raw())) return local(d);
        if (!m_shared) m_shared = g_sinter_thread.acquire();
        return g_sinter_thread.lookup(*m_shared, d);
    }

    // One claimant per compilation. Contending threads keep interpreting.
    // Publishing ready releases both immutable addresses to hot callers.
    void * tick(entry * & jit, entry * caller, unsigned threshold) {
        auto & e = *jit;
        auto state = e.m_state.load(std::memory_order_acquire);
        // Zero-cost fast path once a slot is decided (compiled or declined).
        if (LEAN_LIKELY(state == cache::ready)) {
            if (LEAN_UNLIKELY(m_trace != nullptr)) record_hit(e, 1);
            return e.m_addr;
        }
        if (LEAN_LIKELY(state == cache::declined)) {
            if (LEAN_UNLIKELY(m_trace != nullptr)) record_hit(e, 0);
            return nullptr;
        }
        if (m_automatic && e.m_shared) {
            ++m_work;
            if (resolve_threshold() == cache::direct) bump_warmup(&e);
        }
        // Large tactic libraries can touch hundreds of helpers a few times
        // each. Wait for sustained use before compiling their object code,
        // even if another worker has already started the provider.
        if (e.m_shared && !m_override && !e.m_scalar && m_shared->m_broad.load(std::memory_order_relaxed))
            threshold = e.m_broad_threshold;
        while (state < cache::compiling || state == cache::retry) {
            auto next = state + 1 >= threshold ? cache::compiling : state + 1;
            if (next == cache::compiling && !can_start(e)) return nullptr;
            if (!e.m_state.compare_exchange_weak(state, next, std::memory_order_acq_rel)) continue;
            if (next != cache::compiling) return nullptr;
            m_automatic = false;
            state = (e.m_shared ? m_shared.get() : m_local.get())->compile(e);
            e.m_state.store(state, std::memory_order_release);
            if (state == cache::ready) {
                if (m_trace) {
                    sstream msg;
                    msg << "[sinter-meta] " << decl_fun_id(e.ir()) << " published";
                    fprintf(stderr, "%s\n", msg.str().c_str());
                }
                if (caller && caller->m_shared == e.m_shared) {
                    unsigned expected = cache::declined;
                    caller->m_state.compare_exchange_strong(expected, cache::retry);
                }
            }
            break;
        }
        if (state == cache::legacy) {
            jit = local(e.ir());
            return jit ? tick(jit, caller, 1) : nullptr;
        }
        if (m_trace && (state == cache::ready || state == cache::declined))
            record_hit(e, state == cache::ready);
        return state == cache::ready ? e.m_addr : nullptr;
    }
};

class tier0_compiler;

class interpreter {
    friend class tier0_compiler;
    std::optional<sinter_dispatch> m_sinter;
    // stack of IR variable slots
    std::vector<value> m_arg_stack;
    // stack of join points
    std::vector<fn_body const *> m_jp_stack;
    struct frame {
        name m_fn;
        // base pointers into the stack above
        size_t m_arg_bp;
        size_t m_jp_bp;
        sinter_meta_cache::entry * m_jit = nullptr;

        frame(name const & mFn, size_t mArgBp, size_t mJpBp) : m_fn(mFn), m_arg_bp(mArgBp), m_jp_bp(mJpBp) {}
    };
    std::vector<frame> m_call_stack;
    elab_environment const & m_env;
    options const & m_opts;
    // if `false`, use IR code where possible
    bool m_prefer_native;
    struct constant_cache_entry {
      bool m_is_scalar;
      value m_val;
    };
    // caches values of nullary functions ("constants")
    name_hash_map<constant_cache_entry> m_constant_cache;
    struct symbol_cache_entry {
        // looking up IR from .oleans is slow enough to warrant its own cache; but as local IR can
        // be backtracked, this cache needs to be local as well.
        decl m_decl;
        native_symbol_cache_entry m_native;
        // `sinter_dispatch` keeps the owning cache alive. Never publish
        // the entry in the process-wide native symbol cache.
        mutable sinter_meta_cache::entry * m_jit = nullptr;
    };
    // caches symbol lookup successes _and_ failures
    name_hash_map<symbol_cache_entry> m_symbol_cache;
    /* Direct-mapped cache in front of `m_symbol_cache`, keyed by the address of persistent names
       (e.g. those in IR loaded from .oleans). They outlive the interpreter, so an address cannot
       be reused by another name while it runs. Entries point into the node-based `m_symbol_cache`,
       which is never erased from. */
    struct symbol_ptr_cache_entry {
        lean_object * m_key = nullptr;
        symbol_cache_entry const * m_val = nullptr;
    };
    static constexpr size_t symbol_ptr_cache_size = 1024;
    // allocated on the first persistent lookup
    std::unique_ptr<symbol_ptr_cache_entry[]> m_symbol_ptr_cache;

    /** \brief Get current stack frame */
    inline frame & get_frame() {
        return m_call_stack.back();
    }

    /** \brief Get reference to stack slot of IR variable */
    inline value & var(var_id const & v) {
        // variables are 1-indexed
        size_t i = get_frame().m_arg_bp + v.get_small_value() - 1;
        lean_assert(i < m_arg_stack.size());
        return m_arg_stack[i];
    }

    /** \brief Get reference to stack slot of a join point */
    inline fn_body const * & get_jp(jp_id const & j) {
        // join points are 1-indexed
        size_t i = get_frame().m_jp_bp + j.get_small_value() - 1;
        lean_assert(i < m_jp_stack.size());
        return m_jp_stack[i];
    }

public:
    template<class T>
    static inline T with_interpreter(elab_environment const & env, options const & opts, name const & fn, std::function<T(interpreter &)> const & f) {
        if (g_interpreter && is_eqp(g_interpreter->m_env, env) && is_eqp(g_interpreter->m_opts, opts)) {
            return f(*g_interpreter);
        } else {
            // We changed threads or the closure was stored and called in a different context.
            time_task t("interpretation", opts, fn);
            scope_trace_env scope_trace(env, opts);
            // the caches contain data from the Environment, so we cannot reuse them when changing it
            interpreter interp(env, opts, fn);
            flet<interpreter *> fl(g_interpreter, &interp);
            return f(interp);
        }
    }

private:
    value eval_arg(arg const & a) {
        // an "irrelevant" argument is type- or proof-erased; we can use an arbitrary value for it
        return arg_is_irrelevant(a) ? box(0) : var(arg_var_id(a));
    }

    // Reserve the entire window before reading sources. The caller frame
    // remains current, and no reference into the vector spans its growth.
    void push_args(array_ref<arg> const & args) {
        auto base = m_arg_stack.size();
        m_arg_stack.resize(base + args.size());
        for (size_t i = 0; i < args.size(); ++i)
            m_arg_stack[base + i] = eval_arg(args[i]);
    }

    /** \brief Allocate constructor object with given tag and arguments */
    object * alloc_ctor(ctor_info const & i, array_ref<arg> const & args) {
        size_t tag = ctor_info_tag(i).get_small_value();
        // number of boxed object fields
        size_t size = ctor_info_size(i).get_small_value();
        // number of unboxed USize fields (whose byte size the IR is ignorant of)
        size_t usize = ctor_info_usize(i).get_small_value();
        // byte size of all other unboxed fields
        size_t ssize = ctor_info_ssize(i).get_small_value();
        if (size == 0 && usize == 0 && ssize == 0) {
            // a constructor without data is optimized to a tagged pointer
            return box(tag);
        } else {
            object *o = alloc_cnstr(tag, size, usize * sizeof(void *) + ssize);
            for (size_t i = 0; i < args.size(); i++) {
                cnstr_set(o, i, eval_arg(args[i]).m_obj);
            }
            return o;
        }
    }

    /** \brief Return closure pointing to interpreter stub taking interpreter data, declaration to be called, and partially
        applied arguments. */
    object * mk_stub_closure(decl const & d, unsigned n, object ** args) {
        unsigned cls_size = 3 + decl_params(d).size();
        object * cls = alloc_closure(get_stub(cls_size), cls_size, 3 + n);
        closure_set(cls, 0, m_env.to_obj_arg());
        closure_set(cls, 1, m_opts.to_obj_arg());
        closure_set(cls, 2, d.to_obj_arg());
        for (unsigned i = 0; i < n ; i++)
            closure_set(cls, 3 + i, args[i]);
        return cls;
    }

    /** \brief Partial application of a top-level function to owned arguments. */
    object * mk_pap(name const & fn, unsigned n, object ** args) {
        const symbol_cache_entry& sym = lookup_symbol(fn);
        // point closure at interpreter stub
        if (!sym.m_native.m_addr) return mk_stub_closure(sym.m_decl, n, args);
        // point closure directly at native symbol
        object * cls = alloc_closure(sym.m_native.m_addr, decl_params(sym.m_decl).size(), n);
        for (unsigned i = 0; i < n; i++) closure_set(cls, i, args[i]);
        return cls;
    }

    value eval_other_expr(expr const & e, type t) {
        switch (expr_tag(e)) {
            case expr_kind::Ctor:
                return value { alloc_ctor(expr_ctor_info(e), expr_ctor_args(e)) };
            case expr_kind::Reset: { // release fields if unique reference in preparation for `Reuse` below
                object * o = var(expr_reset_obj(e)).m_obj;
                if (is_exclusive(o)) {
                    for (size_t i = 0; i < expr_reset_num_objs(e).get_small_value(); i++) {
                        cnstr_release(o, i);
                    }
                    return o;
                } else {
                    dec_ref(o);
                    return box(0);
                }
            }
            case expr_kind::Reuse: { // reuse dead allocation if possible
                object * o = var(expr_reuse_obj(e)).m_obj;
                // check if `Reset` above had a unique reference it consumed
                if (is_scalar(o)) {
                    // fall back to regular allocation
                    return alloc_ctor(expr_reuse_ctor(e), expr_reuse_args(e));
                } else {
                    // create new constructor object in-place
                    if (expr_reuse_update_header(e)) {
                        cnstr_set_tag(o, ctor_info_tag(expr_reuse_ctor(e)).get_small_value());
                    }
                    for (size_t i = 0; i < expr_reuse_args(e).size(); i++) {
                        cnstr_set(o, i, eval_arg(expr_reuse_args(e)[i]).m_obj);
                    }
                    return o;
                }
            }
            case expr_kind::Proj:
            case expr_kind::FAp:
                lean_unreachable(); // handled by eval_body
            case expr_kind::UProj: // USize field access
                return cnstr_get_usize(var(expr_uproj_obj(e)).m_obj, expr_uproj_idx(e).get_small_value());
            case expr_kind::SProj: { // other unboxed field access
                size_t offset = expr_sproj_idx(e).get_small_value() * sizeof(void *) +
                                expr_sproj_offset(e).get_small_value();
                object * o = var(expr_sproj_obj(e)).m_obj;
                switch (t) {
                    case type::Float: return value::from_float(cnstr_get_float(o, offset));
                    case type::Float32: return value::from_float32(cnstr_get_float32(o, offset));
                    case type::UInt8: return cnstr_get_uint8(o, offset);
                    case type::UInt16: return cnstr_get_uint16(o, offset);
                    case type::UInt32: return cnstr_get_uint32(o, offset);
                    case type::UInt64: return cnstr_get_uint64(o, offset);
                    case type::USize:
                    case type::Irrelevant:
                    case type::Void:
                    case type::Object:
                    case type::Tagged:
                    case type::TObject:
                    case type::Struct:
                    case type::Union:
                        break;
                }
                throw exception("invalid instruction");
            }
            case expr_kind::PAp: { // unsatured (partial) application of top-level function
                object ** args = static_cast<object **>(LEAN_ALLOCA(expr_pap_args(e).size() * sizeof(object *))); // NOLINT
                for (size_t i = 0; i < expr_pap_args(e).size(); i++) {
                    args[i] = eval_arg(expr_pap_args(e)[i]).m_obj;
                }
                return mk_pap(expr_pap_fun(e), expr_pap_args(e).size(), args);
            }
            case expr_kind::Ap: { // (saturated or unsatured) application of closure; mostly handled by runtime
                object ** args = static_cast<object **>(LEAN_ALLOCA(expr_ap_args(e).size() * sizeof(object *))); // NOLINT
                for (size_t i = 0; i < expr_ap_args(e).size(); i++) {
                    args[i] = eval_arg(expr_ap_args(e)[i]).m_obj;
                }
                object * r = apply_n(var(expr_ap_fun(e)).m_obj, expr_ap_args(e).size(), args);
                return r;
            }
            case expr_kind::Box: // box unboxed value
                return box_t(var(expr_box_obj(e)).m_num, expr_box_type(e));
            case expr_kind::Unbox: // unbox boxed value
                return unbox_t(var(expr_unbox_obj(e)).m_obj, t);
            case expr_kind::Lit: // load numeric or string literal
                switch (lit_val_tag(expr_lit_val(e))) {
                    case lit_val_kind::Num: {
                        nat const & n = lit_val_num(expr_lit_val(e));
                        switch (t) {
                            case type::Float:
                                lean_inc(n.raw());
                                return value::from_float(lean_float_of_nat(n.raw()));
                            case type::Float32:
                                lean_inc(n.raw());
                                return value::from_float32(lean_float32_of_nat(n.raw()));
                            case type::UInt8:
                            case type::UInt16:
                            case type::UInt32:
                            case type::USize:
                                return lean_usize_of_nat(n.raw());
                            case type::UInt64:
                                return lean_uint64_of_nat(n.raw());
                            // `nat` literal
                            case type::Object:
                            case type::Tagged:
                            case type::TObject:
                                return n.to_obj_arg();
                            case type::Irrelevant:
                            case type::Void:
                                break;
                            case type::Union:
                            case type::Struct:
                                break;
                        }
                        throw exception("invalid instruction");
                    }
                    case lit_val_kind::Str:
                        return lit_val_str(expr_lit_val(e)).to_obj_arg();
                }
                break;
            case expr_kind::IsShared: {
                object * o = var(expr_is_shared_obj(e)).m_obj;
                return is_scalar(o) || !is_exclusive(o);
            }
            case expr_kind::IsTaggedPtr:
                return !is_scalar(var(expr_is_tagged_ptr_obj(e)).m_obj);
        }
        throw exception(sstream() << "unexpected instruction kind " << static_cast<unsigned>(expr_tag(e)));
    }

    void check_system() {
        try {
            lean::check_system("interpreter");
        } catch (stack_space_exception & ex) {
            sstream ss;
            ss << ex.what() << "\n";
            ss << "interpreter stacktrace:\n";
            for (unsigned i = 0; i < m_call_stack.size(); i++) {
                ss << "#" << (i + 1) << " " << m_call_stack[m_call_stack.size() - i - 1].m_fn << "\n";
            }
            throw throwable(ss);
        }
    }

    void * tick_sinter(sinter_meta_cache::entry * & e) {
        size_t n = m_call_stack.size();
        auto * target = m_sinter->tick(e, n > 1 ? m_call_stack[n-2].m_jit : nullptr,
                                       e->m_shared ? m_sinter->resolve_threshold() : sinter_meta_cache::direct);
        get_frame().m_jit = e;
        return target;
    }

    // Keep both entries out of m_native. Escaping closures need a code pin.
    value invoke_sinter(sinter_meta_cache::entry const & e, void * target) {
        auto const & d = e.ir();
        auto const & ps = decl_params(d);
        if (e.m_raw) {
            static constexpr uint64 (*calls[])(void *, value const *) = {
                sinter_call<0>, sinter_call<1>, sinter_call<2>, sinter_call<3>, sinter_call<4>,
                sinter_call<5>, sinter_call<6>, sinter_call<7>, sinter_call<8>,
                sinter_call<9>, sinter_call<10>, sinter_call<11>, sinter_call<12>,
                sinter_call<13>, sinter_call<14>, sinter_call<15>, sinter_call<16>
            };
            auto * inputs = ps.size() ? m_arg_stack.data() + get_frame().m_arg_bp : nullptr;
            uint64 bits = calls[ps.size()](e.m_raw, inputs);
            if (decl_type(d) == type::Float) return value::from_float(std::bit_cast<double>(bits));
            if (decl_type(d) == type::Float32)
                return value::from_float32(std::bit_cast<float>(static_cast<uint32>(bits)));
            return type_is_scalar(decl_type(d)) ? value(bits) : value(reinterpret_cast<object *>(bits));
        }
        // Compatibility with providers that implement only the v1 boxed API.
        object * args[16];
        for (size_t i = 0; i < ps.size(); ++i) {
            args[i] = box_t(m_arg_stack[get_frame().m_arg_bp + i], param_type(ps[i]));
            if (param_borrow(ps[i]) && !type_is_scalar(param_type(ps[i]))) inc(args[i]);
        }
        object * o = ps.size() ? curry(target, ps.size(), args)
                               : reinterpret_cast<object *(*)()>(target)();
        type t = decl_type(d);
        if (!type_is_scalar(t)) return o;
        value r = unbox_t(o, t);
        dec(o);
        return r;
    }

    value eval_body(fn_body const & b0, sinter_meta_cache::entry * jit) {
        check_system();

        // make reference reassignable...
        std::reference_wrapper<fn_body const> b(b0);
        while (true) {
            DEBUG_CODE(lean_trace(*g_interpreter_step,
                                  tout() << std::string(m_call_stack.size(), ' ') << format_fn_body_head(b) << "\n";);)
            switch (fn_body_tag(b)) {
                case fn_body_kind::VDecl: { // variable declaration
                    expr const & e = fn_body_vdecl_expr(b);
                    fn_body const & cont = fn_body_vdecl_cont(b);
                    // tail recursion?
                    if (fn_body_tag(cont) == fn_body_kind::Ret && expr_tag(e) == expr_kind::FAp &&
                        !arg_is_irrelevant(fn_body_ret_arg(cont)) &&
                        arg_var_id(fn_body_ret_arg(cont)) == fn_body_vdecl_var(b) &&
                        expr_fap_fun(e) == get_frame().m_fn) {
                        // tail recursion! copy argument values to parameter slots and reset `b`
                        array_ref<arg> const & args = expr_fap_args(e);
                        // argument and parameter slots may overlap, so first copy arguments to end of stack
                        size_t old_size = m_arg_stack.size();
                        push_args(args);
                        std::copy_n(m_arg_stack.begin() + old_size, args.size(),
                                    m_arg_stack.begin() + get_frame().m_arg_bp);
                        m_arg_stack.resize(old_size);
                        b = b0;
                        check_system();
                        if (jit && jit->pending()) {
                            if (void * target = tick_sinter(jit))
                                return invoke_sinter(*jit, target);
                        }
                        // The parameters are all that is live here, as on entry.
                        if (jit)
                            if (void * code = tier0(*jit)) return run_tier0(code);
                        break;
                    }
                    // Keep frequent field projections and direct calls in
                    // the dispatch loop. Closure applications need their own
                    // stack frame for the temporary argument vector.
                    type t = fn_body_vdecl_type(b);
                    value v;
                    switch (expr_tag(e)) {
                    case expr_kind::Proj:
                        v = cnstr_get(var(expr_proj_obj(e)).m_obj, expr_proj_idx(e).get_small_value());
                        break;
                    case expr_kind::FAp:
                        v = expr_fap_args(e).size() ? call(expr_fap_fun(e), expr_fap_args(e))
                                                   : load(expr_fap_fun(e), t);
                        break;
                    default:
                        v = eval_other_expr(e, t);
                    }
                    // Evaluate the destination only after a possible stack resize.
                    var(fn_body_vdecl_var(b)) = v;
                    DEBUG_CODE(lean_trace(*g_interpreter_step,
                                          tout() << std::string(m_call_stack.size(), ' ') << "=> x_";
                                          tout() << fn_body_vdecl_var(b).get_small_value() << " = ";
                                          print_value(tout(), var(fn_body_vdecl_var(b)), fn_body_vdecl_type(b));
                                          tout() << "\n";);)
                    b = fn_body_vdecl_cont(b);
                    break;
                }
                case fn_body_kind::JDecl: { // join-point declaration; store in stack slot just like variables
                    get_jp(fn_body_jdecl_id(b)) = &b.get();
                    b = fn_body_jdecl_cont(b);
                    break;
                }
                case fn_body_kind::Set: { // set boxed field of unique reference
                    object * o = var(fn_body_set_var(b)).m_obj;
                    lean_assert(is_exclusive(o));
                    cnstr_set(o, fn_body_set_idx(b).get_small_value(), eval_arg(fn_body_set_arg(b)).m_obj);
                    b = fn_body_set_cont(b);
                    break;
                }
                case fn_body_kind::SetTag: { // set constructor tag of unique reference
                    object * o = var(fn_body_set_tag_var(b)).m_obj;
                    lean_assert(is_exclusive(o));
                    cnstr_set_tag(o, fn_body_set_tag_cidx(b).get_small_value());
                    b = fn_body_set_tag_cont(b);
                    break;
                }
                case fn_body_kind::USet: { // set USize field of unique reference
                    object * o = var(fn_body_uset_target(b)).m_obj;
                    lean_assert(is_exclusive(o));
                    cnstr_set_usize(o, fn_body_uset_idx(b).get_small_value(), var(fn_body_uset_source(b)).m_num);
                    b = fn_body_uset_cont(b);
                    break;
                }
                case fn_body_kind::SSet: { // set other unboxed field of unique reference
                    object * o = var(fn_body_sset_target(b)).m_obj;
                    size_t offset = fn_body_sset_idx(b).get_small_value() * sizeof(void *) +
                                    fn_body_sset_offset(b).get_small_value();
                    value v = var(fn_body_sset_source(b));
                    lean_assert(is_exclusive(o));
                    switch (fn_body_sset_type(b)) {
                        case type::Float: cnstr_set_float(o, offset, v.m_float); break;
                        case type::Float32: cnstr_set_float32(o, offset, v.m_float32); break;
                        case type::UInt8: cnstr_set_uint8(o, offset, v.m_num); break;
                        case type::UInt16: cnstr_set_uint16(o, offset, v.m_num); break;
                        case type::UInt32: cnstr_set_uint32(o, offset, v.m_num); break;
                        case type::UInt64: cnstr_set_uint64(o, offset, v.m_num); break;
                        case type::USize:
                        case type::Irrelevant:
                        case type::Void:
                        case type::Object:
                        case type::Tagged:
                        case type::TObject:
                        case type::Struct:
                        case type::Union:
                            throw exception(sstream() << "invalid instruction");
                    }
                    b = fn_body_sset_cont(b);
                    break;
                }
                case fn_body_kind::Inc: // increment reference counter
                    inc(var(fn_body_inc_var(b)).m_obj, fn_body_inc_val(b).get_small_value());
                    b = fn_body_inc_cont(b);
                    break;
                case fn_body_kind::Dec: { // decrement reference counter
                    size_t n = fn_body_dec_val(b).get_small_value();
                    for (size_t i = 0; i < n; i++) {
                        dec(var(fn_body_dec_var(b)).m_obj);
                    }
                    b = fn_body_dec_cont(b);
                    break;
                }
                case fn_body_kind::Del: // delete object of unique reference
                    lean_del_object(var(fn_body_del_var(b)).m_obj);
                    b = fn_body_del_cont(b);
                    break;
                case fn_body_kind::Case: { // branch according to constructor tag
                    array_ref<alt_core> const & alts = fn_body_case_alts(b);
                    unsigned tag;
                    value v = var(fn_body_case_var(b));
                    if (type_is_scalar(fn_body_case_var_type(b))) {
                        tag = v.m_num;
                    } else {
                        tag = lean_obj_tag(v.m_obj);
                    }
                    for (alt_core const & a : alts) {
                        switch (alt_core_tag(a)) {
                            case alt_core_kind::Ctor:
                                if (tag == ctor_info_tag(alt_core_ctor_info(a)).get_small_value()) {
                                    b = alt_core_ctor_cont(a);
                                    goto done;
                                }
                                break;
                            case alt_core_kind::Default:
                                b = alt_core_default_cont(a);
                                goto done;
                        }
                    }
                    throw exception("incomplete case");
                    done: break;
                }
                case fn_body_kind::Ret:
                    return eval_arg(fn_body_ret_arg(b));
                case fn_body_kind::Jmp: { // jump to join-point
                    fn_body const & jp = *get_jp(fn_body_jmp_jp(b));
                    lean_assert(fn_body_jdecl_params(jp).size() == fn_body_jmp_args(b).size());
                    for (size_t i = 0; i < fn_body_jdecl_params(jp).size(); i++) {
                        var(param_var(fn_body_jdecl_params(jp)[i])) = eval_arg(fn_body_jmp_args(b)[i]);
                    }
                    b = fn_body_jdecl_body(jp);
                    break;
                }
                case fn_body_kind::Unreachable:
                    throw exception("unreachable code");
            }
        }
    }

    /** \brief The baseline code of a declaration, compiled on its second call. The first run has
        then resolved the symbols of the calls it took. */
    void * tier0(sinter_meta_cache::entry & e);

    value run_tier0(void * code);

    /** \brief Call the body of `d`, assuming that its arguments have already been pushed */
    value eval_decl_body(decl const & d, symbol_cache_entry const * sym = nullptr) {
        // Cached JIT slot skips lookup and the publication state machine on
        // repeated calls for both compiled (ready) and declined declarations.
        sinter_meta_cache::entry * jit = nullptr;
        if (m_sinter) {
            if (auto * cached = sym ? sym->m_jit : nullptr) {
                auto st = cached->m_state.load(std::memory_order_acquire);
                if (LEAN_LIKELY(!m_sinter->m_trace)) {
                    if (st == sinter_meta_cache::ready) {
                        get_frame().m_jit = cached;
                        check_system();
                        return invoke_sinter(*cached, cached->m_addr);
                    }
                    if (st == sinter_meta_cache::declined) {
                        get_frame().m_jit = cached;
                        if (void * code = tier0(*cached)) return run_tier0(code);
                        fn_body const & b = decl_fun_body(d);
                        m_arg_stack.resize(get_frame().m_arg_bp + decl_max_var(d).get_small_value());
                        m_jp_stack.resize(get_frame().m_jp_bp + decl_max_jp(d).get_small_value());
                        return eval_body(b, cached);
                    }
                }
                jit = cached;
            }
        }
        fn_body const & b = decl_fun_body(d);
        if (!jit && m_sinter) {
            jit = m_sinter->lookup(d);
            if (sym && jit) sym->m_jit = jit;
        }
        if (jit) {
            get_frame().m_jit = jit;
            if (void * target = tick_sinter(jit)) {
                if (sym) sym->m_jit = jit;
                check_system();
                return invoke_sinter(*jit, target);
            }
            if (sym) sym->m_jit = jit;
            if (jit)
                if (void * code = tier0(*jit)) return run_tier0(code);
        }
        m_arg_stack.resize(get_frame().m_arg_bp + decl_max_var(d).get_small_value());
        m_jp_stack.resize(get_frame().m_jp_bp + decl_max_jp(d).get_small_value());
        return eval_body(b, jit);
    }

    // specify argument base pointer explicitly because we've usually already pushed some function arguments
    void push_frame(decl const & d, size_t arg_bp) {
        DEBUG_CODE({
            lean_trace(*g_interpreter_call,
                       tout() << std::string(m_call_stack.size(), ' ')
                              << decl_fun_id(d);
                       for (size_t i = arg_bp; i < m_arg_stack.size(); i++) {
                           tout() << " "; print_value(tout(), m_arg_stack[i], param_type(decl_params(d)[i - arg_bp]));
                       }
                       tout() << "\n";);
        });
        m_call_stack.emplace_back(decl_fun_id(d), arg_bp, m_jp_stack.size());
    }

    void pop_frame(value DEBUG_CODE(r), type DEBUG_CODE(t)) {
        m_arg_stack.resize(get_frame().m_arg_bp);
        m_jp_stack.resize(get_frame().m_jp_bp);
        m_call_stack.pop_back();
        DEBUG_CODE({
            lean_trace(*g_interpreter_call,
                       tout() << std::string(m_call_stack.size(), ' ')
                              << "=> ";
                       print_value(tout(), r, t);
                       tout() << "\n";);
       });
    }

    /** \brief Return cached lookup result for given unmangled function name in the current binary. */
    const symbol_cache_entry& lookup_symbol(name const & fn) {
        lean_object * k = fn.raw();
        if (lean_is_scalar(k) || !lean_is_persistent(k))
            return lookup_symbol_core(fn);
        if (!m_symbol_ptr_cache)
            m_symbol_ptr_cache = std::make_unique<symbol_ptr_cache_entry[]>(symbol_ptr_cache_size);
        symbol_ptr_cache_entry & c = m_symbol_ptr_cache[(reinterpret_cast<size_t>(k) >> 4) & (symbol_ptr_cache_size - 1)];
        if (c.m_key == k)
            return *c.m_val;
        symbol_cache_entry const & e = lookup_symbol_core(fn);
        c.m_key = k;
        c.m_val = &e;
        return e;
    }

    const symbol_cache_entry& lookup_symbol_core(name const & fn) {
        auto e = m_symbol_cache.find(fn);
        if (e != m_symbol_cache.end()) {
            return e->second;
        }
        std::shared_lock<std::shared_mutex> lock(*g_native_symbol_cache_mutex);
        auto ne = g_native_symbol_cache->find(fn);
        if (ne != g_native_symbol_cache->end()) {
            symbol_cache_entry e_new { get_decl(fn), ne->second };
            return m_symbol_cache.emplace(fn, std::move(e_new)).first->second;
        }
        lock.unlock();
        std::unique_lock<std::shared_mutex> unique_lock(*g_native_symbol_cache_mutex);
        ne = g_native_symbol_cache->find(fn);
        if (ne != g_native_symbol_cache->end()) {
            symbol_cache_entry e_new { get_decl(fn), ne->second };
            return m_symbol_cache.emplace(fn, std::move(e_new)).first->second;
        }
        symbol_cache_entry e_new { get_decl(fn), {nullptr, false} };
        if (decl_tag(e_new.m_decl) == decl_kind::Extern)
            e_new.m_native.m_prim = find_prim(fn);
        bool is_extern = decl_tag(e_new.m_decl) == decl_kind::Extern;
        if ((m_prefer_native || is_extern || has_init_attribute(m_env, fn)) &&
            (is_extern || !is_from_non_native_module(fn))) {
            string_ref mangled = get_symbol_stem(m_env, fn);
            string_ref boxed_mangled = mk_mangled_boxed_name(mangled);
            // check for boxed version first
            if (void *p_boxed = lookup_symbol_in_cur_exe(boxed_mangled.data())) {
                e_new.m_native.m_addr = p_boxed;
                e_new.m_native.m_boxed = true;
            } else {
                // `@[export]` affects only the unboxed symbol name
                if (optional<name> n = get_export_name_for(m_env, fn)) {
                    mangled = n->get_string();
                }
                if (void *p = lookup_symbol_in_cur_exe(mangled.data())) {
                    // if there is no boxed version, there are no unboxed parameters, so use default version
                    e_new.m_native.m_addr = p;
                }
            }
        }
        g_native_symbol_cache->insert({ table_key(fn), e_new.m_native });
        return m_symbol_cache.emplace(fn, std::move(e_new)).first->second;
    }

    /** \brief Whether `fn` was imported from a module without native code. Requires `g_native_symbol_cache_mutex`. */
    bool is_from_non_native_module(name const & fn) {
        if (g_non_native_modules->empty())
            return false;
        name mod(lean_get_imported_decl_module(m_env.to_obj_arg(), fn.to_obj_arg()));
        return !mod.is_anonymous() && g_non_native_modules->find(mod) != g_non_native_modules->end();
    }

    /** \brief Retrieve Lean declaration from elab_environment. */
    decl get_decl(name const & fn) {
        option_ref<decl> d = find_ir_decl(m_env, fn);
        if (!d) {
            throw exception(sstream() << "(interpreter) unknown declaration '" << fn << "'");
        }
        return d.get().value();
    }

    /** \brief Evaluate nullary function ("constant"). */
    value load(name const & fn, type t) {
        auto cached_entry = m_constant_cache.find(fn);
        if (cached_entry != m_constant_cache.end()) {
            auto cached = cached_entry->second;
            return cached.m_val;
        }
        auto o_entry = g_init_globals->find(fn);
        if (o_entry != g_init_globals->end()) {
            // persistent, so no `inc` needed
            auto o = o_entry->second;
            return type_is_scalar(t) ? unbox_t(o, t) : o;
        }

        const symbol_cache_entry& e = lookup_symbol(fn);
        if (e.m_native.m_addr) {
            // we can assume that all native code has been initialized (see e.g. `evalConst`)

            // constants do not have boxed wrappers, but we'll survive
            switch (t) {
                case type::Float: return value::from_float(*static_cast<double *>(e.m_native.m_addr));
                case type::Float32: return value::from_float32(*static_cast<float *>(e.m_native.m_addr));
                case type::UInt8: return *static_cast<uint8 *>(e.m_native.m_addr);
                case type::UInt16: return *static_cast<uint16 *>(e.m_native.m_addr);
                case type::UInt32: return *static_cast<uint32 *>(e.m_native.m_addr);
                case type::UInt64: return *static_cast<uint64 *>(e.m_native.m_addr);
                case type::USize: return *static_cast<size_t *>(e.m_native.m_addr);
                case type::Object:
                case type::Tagged:
                case type::TObject:
                case type::Irrelevant:
                case type::Void:
                    return *static_cast<object **>(e.m_native.m_addr);
                case type::Struct:
                case type::Union:
                    throw exception("not implemented yet");
            }
        }

        // no native code, so might be part of the current module
        if (get_regular_init_fn_name_for(m_env, fn)) {
            // We don't know whether `[init]` decls can be re-executed, so let's not.
            throw exception(sstream() << "cannot evaluate `[init]` declaration '" << fn << "' in the same module");
        }
        // `Unreachable` can be from `mkDummyExternDecl`, which may mean that we failed to run the
        // initializer, suggesting some incorrect `meta` phase setup. Let's make sure we give a
        // better signal than a segfault in that case.
        if (fn_body_tag(decl_fun_body(e.m_decl)) == fn_body_kind::Unreachable)
            throw exception(sstream() << "interpreter: cannot evaluate '" << fn
                << "', its IR body is unreachable (likely a dummy extern from incorrect `meta` phase setup)");
        push_frame(e.m_decl, m_arg_stack.size());
        value r = eval_decl_body(e.m_decl);
        pop_frame(r, t);
        m_constant_cache.insert({ fn, constant_cache_entry { type_is_scalar(t), r } });
        return r;
    }

    /* Evaluates primitive `k` as its native implementation does, respecting the IR borrow flags of
       its parameters: see `Array.uget [◾, &obj, usize, ◾] tobj` etc. */
    template<typename A>
    static value eval_prim(prim_kind k, A const & arg) {
        auto n = [&](size_t i) { return arg(i).m_num; };
        auto o = [&](size_t i) { return arg(i).m_obj; };
        switch (k) {
        // All object operands here are borrowed. The runtime handles heap
        // magnitudes and promotion, and returns an owned arithmetic result.
        case prim_kind::nat_add: return lean_nat_add(o(0), o(1));
        case prim_kind::nat_sub: return lean_nat_sub(o(0), o(1));
        case prim_kind::nat_mul: return lean_nat_mul(o(0), o(1));
        case prim_kind::nat_dec_eq: return lean_nat_dec_eq(o(0), o(1));
        case prim_kind::nat_dec_lt: return lean_nat_dec_lt(o(0), o(1));
        case prim_kind::nat_dec_le: return lean_nat_dec_le(o(0), o(1));
        case prim_kind::string_dec_eq: return lean_string_dec_eq(o(0), o(1));
        case prim_kind::int_dec_eq: return lean_int_dec_eq(o(0), o(1));
        case prim_kind::int_dec_lt: return lean_int_dec_lt(o(0), o(1));
        case prim_kind::int_dec_le: return lean_int_dec_le(o(0), o(1));
        case prim_kind::int_add: return lean_int_add(o(0), o(1));
        case prim_kind::int_sub: return lean_int_sub(o(0), o(1));
        case prim_kind::int_mul: return lean_int_mul(o(0), o(1));
        case prim_kind::array_size: return lean_array_get_size(o(1));
        // Argument zero is the erased element type. Only get! variants
        // take an Inhabited default before the array and Nat index.
        case prim_kind::array_fget: return lean_array_fget(o(1), o(2));
        case prim_kind::array_fget_borrowed: return lean_array_fget_borrowed(o(1), o(2));
        case prim_kind::array_get: return lean_array_get(o(1), o(2), o(3));
        case prim_kind::array_get_borrowed: return lean_array_get_borrowed(o(1), o(2), o(3));
        case prim_kind::usize_add: return lean_usize_add(n(0), n(1));
        case prim_kind::usize_sub: return lean_usize_sub(n(0), n(1));
        case prim_kind::usize_mul: return lean_usize_mul(n(0), n(1));
        case prim_kind::usize_div: return lean_usize_div(n(0), n(1));
        case prim_kind::usize_mod: return lean_usize_mod(n(0), n(1));
        case prim_kind::usize_land: return lean_usize_land(n(0), n(1));
        case prim_kind::usize_lor: return lean_usize_lor(n(0), n(1));
        case prim_kind::usize_xor: return lean_usize_xor(n(0), n(1));
        case prim_kind::usize_shift_left: return lean_usize_shift_left(n(0), n(1));
        case prim_kind::usize_shift_right: return lean_usize_shift_right(n(0), n(1));
        case prim_kind::usize_dec_eq: return lean_usize_dec_eq(n(0), n(1));
        case prim_kind::usize_dec_lt: return lean_usize_dec_lt(n(0), n(1));
        case prim_kind::usize_dec_le: return lean_usize_dec_le(n(0), n(1));
        case prim_kind::usize_of_nat: return lean_usize_of_nat(o(0));
        case prim_kind::usize_to_nat: return lean_usize_to_nat(n(0));
        case prim_kind::usize_to_uint64: return lean_usize_to_uint64(n(0));
        case prim_kind::uint64_add: return lean_uint64_add(n(0), n(1));
        case prim_kind::uint64_sub: return lean_uint64_sub(n(0), n(1));
        case prim_kind::uint64_mul: return lean_uint64_mul(n(0), n(1));
        case prim_kind::uint64_div: return lean_uint64_div(n(0), n(1));
        case prim_kind::uint64_mod: return lean_uint64_mod(n(0), n(1));
        case prim_kind::uint64_land: return lean_uint64_land(n(0), n(1));
        case prim_kind::uint64_lor: return lean_uint64_lor(n(0), n(1));
        case prim_kind::uint64_xor: return lean_uint64_xor(n(0), n(1));
        case prim_kind::uint64_shift_left: return lean_uint64_shift_left(n(0), n(1));
        case prim_kind::uint64_shift_right: return lean_uint64_shift_right(n(0), n(1));
        case prim_kind::uint64_dec_eq: return lean_uint64_dec_eq(n(0), n(1));
        case prim_kind::uint64_dec_lt: return lean_uint64_dec_lt(n(0), n(1));
        case prim_kind::uint64_dec_le: return lean_uint64_dec_le(n(0), n(1));
        case prim_kind::uint64_to_usize: return lean_uint64_to_usize(n(0));
        case prim_kind::array_uget: return lean_array_uget(o(1), n(2));
        case prim_kind::array_uget_borrowed:
            return const_cast<object *>(lean_array_uget_borrowed(o(1), n(2)));
        case prim_kind::array_uset: return lean_array_uset(o(1), n(2), o(3));
        case prim_kind::array_usize: return lean_array_size(o(1));
        case prim_kind::none: break;
        }
        lean_unreachable();
    }

    value call(name const & fn, array_ref<arg> const & args) {
        return call_core(fn, args.size(), [&](size_t i) { return eval_arg(args[i]); });
    }

    /** \brief Call `fn`. `arg` reads an argument, possibly from the current frame. */
    template<typename A>
    value call_core(name const & fn, size_t nargs, A const & arg) {
        size_t old_size = m_arg_stack.size();
        value r;
        const symbol_cache_entry& e = lookup_symbol(fn);
        if (e.m_native.m_prim != prim_kind::none)
            return eval_prim(e.m_native.m_prim, arg);
        type t = decl_type(e.m_decl);
        if (e.m_native.m_addr) {
            // Common constructor overrides such as Expr.app consume two
            // object words. Keep the ordinary frame for reentry and traces.
            if (nargs == 2 && !e.m_native.m_boxed && !type_is_scalar(t) &&
                !type_is_scalar(param_type(decl_params(e.m_decl)[0])) &&
                !type_is_scalar(param_type(decl_params(e.m_decl)[1]))) {
                object * a = arg(0).m_obj;
                object * b = arg(1).m_obj;
                push_frame(e.m_decl, old_size);
                r = reinterpret_cast<object *(*)(object *, object *)>(e.m_native.m_addr)(a, b);
                pop_frame(r, t);
                return r;
            }
            object ** args2 = static_cast<object **>(LEAN_ALLOCA(nargs * sizeof(object *))); // NOLINT
            for (size_t i = 0; i < nargs; i++) {
                type t = param_type(decl_params(e.m_decl)[i]);
                args2[i] = box_t(arg(i), t);
                if (e.m_native.m_boxed && param_borrow(decl_params(e.m_decl)[i])) {
                    // NOTE: If we chose the boxed version where the IR chose the unboxed one, we need to manually increment
                    // originally borrowed parameters because the wrapper will decrement these after the call.
                    // Basically the wrapper is more homogeneous (removing both unboxed and borrowed parameters) than we
                    // would need in this instance.
                    // A scalar parameter would break this: `box_t` allocates a box that this call alone owns and the
                    // wrapper's decrement frees. `Lean.IR.ToIR.lowerParam` establishes that such a parameter is owned.
                    lean_assert(!type_is_scalar(t));
                    inc(args2[i]);
                }
            }
            push_frame(e.m_decl, old_size);
            lean_assert(!type_is_scalar(t) || e.m_native.m_boxed);
            object * o = curry(e.m_native.m_addr, nargs, args2);
            if (type_is_scalar(t)) {
                // NOTE: this unboxing does not exist in the IR, so we should manually consume `o`
                r = unbox_t(o, t);
                lean_dec(o);
            } else {
                r = o;
            }
        } else {
            if (decl_tag(e.m_decl) == decl_kind::Extern) {
                string_ref mangled = get_symbol_stem(m_env, fn);
                string_ref boxed_mangled = mk_mangled_boxed_name(mangled);
                throw exception(sstream() << "Could not find native implementation of external declaration '" << fn
                                          << "' (symbols '" << boxed_mangled.data() << "' or '" << mangled.data() << "').\n"
                                          << "For declarations from `Init`, `Std`, or `Lean`, you need to set `supportInterpreter := true` "
                                          << "in the relevant `lean_exe` statement in your `lakefile.lean`.");
            }
            // Reserve the window before reading. No reference into the stack spans its growth.
            m_arg_stack.resize(old_size + nargs);
            for (size_t i = 0; i < nargs; ++i) m_arg_stack[old_size + i] = arg(i);
            push_frame(e.m_decl, old_size);
            r = eval_decl_body(e.m_decl, &e);
        }
        pop_frame(r, t);
        return r;
    }

    // closure stub
    object * stub_m(object ** args) {
        decl d(args[2]);
        size_t old_size = m_arg_stack.size();
        size_t count = decl_params(d).size();
        m_arg_stack.resize(old_size + count);
        for (size_t i = 0; i < count; ++i)
            m_arg_stack[old_size + i] = args[3 + i];
        push_frame(d, old_size);
        object * r = eval_decl_body(d).m_obj;
        pop_frame(r, type::TObject);
        return r;
    }

    // static closure stub
    static object * stub_m_aux(object ** args) {
        elab_environment env(args[0]);
        options opts(args[1]);
        return with_interpreter<object *>(env, opts, decl_fun_id(TO_REF(decl, args[2])), [&](interpreter & interp) {
            return interp.stub_m(args);
        });
    }

    // python3 -c 'for i in range(1,17): print(f"    static object * stub_{i}_aux(" + ", ".join([f"object * x_{j}" for j in range(1,i+1)]) + ") { object * args[] = { " + ", ".join([f"x_{j}" for j in range(1,i+1)]) + " }; return interpreter::stub_m_aux(args); }")'
    static object * stub_1_aux(object * x_1) { object * args[] = { x_1 }; return interpreter::stub_m_aux(args); }
    static object * stub_2_aux(object * x_1, object * x_2) { object * args[] = { x_1, x_2 }; return interpreter::stub_m_aux(args); }
    static object * stub_3_aux(object * x_1, object * x_2, object * x_3) { object * args[] = { x_1, x_2, x_3 }; return interpreter::stub_m_aux(args); }
    static object * stub_4_aux(object * x_1, object * x_2, object * x_3, object * x_4) { object * args[] = { x_1, x_2, x_3, x_4 }; return interpreter::stub_m_aux(args); }
    static object * stub_5_aux(object * x_1, object * x_2, object * x_3, object * x_4, object * x_5) { object * args[] = { x_1, x_2, x_3, x_4, x_5 }; return interpreter::stub_m_aux(args); }
    static object * stub_6_aux(object * x_1, object * x_2, object * x_3, object * x_4, object * x_5, object * x_6) { object * args[] = { x_1, x_2, x_3, x_4, x_5, x_6 }; return interpreter::stub_m_aux(args); }
    static object * stub_7_aux(object * x_1, object * x_2, object * x_3, object * x_4, object * x_5, object * x_6, object * x_7) { object * args[] = { x_1, x_2, x_3, x_4, x_5, x_6, x_7 }; return interpreter::stub_m_aux(args); }
    static object * stub_8_aux(object * x_1, object * x_2, object * x_3, object * x_4, object * x_5, object * x_6, object * x_7, object * x_8) { object * args[] = { x_1, x_2, x_3, x_4, x_5, x_6, x_7, x_8 }; return interpreter::stub_m_aux(args); }
    static object * stub_9_aux(object * x_1, object * x_2, object * x_3, object * x_4, object * x_5, object * x_6, object * x_7, object * x_8, object * x_9) { object * args[] = { x_1, x_2, x_3, x_4, x_5, x_6, x_7, x_8, x_9 }; return interpreter::stub_m_aux(args); }
    static object * stub_10_aux(object * x_1, object * x_2, object * x_3, object * x_4, object * x_5, object * x_6, object * x_7, object * x_8, object * x_9, object * x_10) { object * args[] = { x_1, x_2, x_3, x_4, x_5, x_6, x_7, x_8, x_9, x_10 }; return interpreter::stub_m_aux(args); }
    static object * stub_11_aux(object * x_1, object * x_2, object * x_3, object * x_4, object * x_5, object * x_6, object * x_7, object * x_8, object * x_9, object * x_10, object * x_11) { object * args[] = { x_1, x_2, x_3, x_4, x_5, x_6, x_7, x_8, x_9, x_10, x_11 }; return interpreter::stub_m_aux(args); }
    static object * stub_12_aux(object * x_1, object * x_2, object * x_3, object * x_4, object * x_5, object * x_6, object * x_7, object * x_8, object * x_9, object * x_10, object * x_11, object * x_12) { object * args[] = { x_1, x_2, x_3, x_4, x_5, x_6, x_7, x_8, x_9, x_10, x_11, x_12 }; return interpreter::stub_m_aux(args); }
    static object * stub_13_aux(object * x_1, object * x_2, object * x_3, object * x_4, object * x_5, object * x_6, object * x_7, object * x_8, object * x_9, object * x_10, object * x_11, object * x_12, object * x_13) { object * args[] = { x_1, x_2, x_3, x_4, x_5, x_6, x_7, x_8, x_9, x_10, x_11, x_12, x_13 }; return interpreter::stub_m_aux(args); }
    static object * stub_14_aux(object * x_1, object * x_2, object * x_3, object * x_4, object * x_5, object * x_6, object * x_7, object * x_8, object * x_9, object * x_10, object * x_11, object * x_12, object * x_13, object * x_14) { object * args[] = { x_1, x_2, x_3, x_4, x_5, x_6, x_7, x_8, x_9, x_10, x_11, x_12, x_13, x_14 }; return interpreter::stub_m_aux(args); }
    static object * stub_15_aux(object * x_1, object * x_2, object * x_3, object * x_4, object * x_5, object * x_6, object * x_7, object * x_8, object * x_9, object * x_10, object * x_11, object * x_12, object * x_13, object * x_14, object * x_15) { object * args[] = { x_1, x_2, x_3, x_4, x_5, x_6, x_7, x_8, x_9, x_10, x_11, x_12, x_13, x_14, x_15 }; return interpreter::stub_m_aux(args); }
    static object * stub_16_aux(object * x_1, object * x_2, object * x_3, object * x_4, object * x_5, object * x_6, object * x_7, object * x_8, object * x_9, object * x_10, object * x_11, object * x_12, object * x_13, object * x_14, object * x_15, object * x_16) { object * args[] = { x_1, x_2, x_3, x_4, x_5, x_6, x_7, x_8, x_9, x_10, x_11, x_12, x_13, x_14, x_15, x_16 }; return interpreter::stub_m_aux(args); }

    void * get_stub(unsigned params) {
        switch (params) {
            case 0: lean_unreachable();
            case 1: return reinterpret_cast<void *>(stub_1_aux);
            case 2: return reinterpret_cast<void *>(stub_2_aux);
            case 3: return reinterpret_cast<void *>(stub_3_aux);
            case 4: return reinterpret_cast<void *>(stub_4_aux);
            case 5: return reinterpret_cast<void *>(stub_5_aux);
            case 6: return reinterpret_cast<void *>(stub_6_aux);
            case 7: return reinterpret_cast<void *>(stub_7_aux);
            case 8: return reinterpret_cast<void *>(stub_8_aux);
            case 9: return reinterpret_cast<void *>(stub_9_aux);
            case 10: return reinterpret_cast<void *>(stub_10_aux);
            case 11: return reinterpret_cast<void *>(stub_11_aux);
            case 12: return reinterpret_cast<void *>(stub_12_aux);
            case 13: return reinterpret_cast<void *>(stub_13_aux);
            case 14: return reinterpret_cast<void *>(stub_14_aux);
            case 15: return reinterpret_cast<void *>(stub_15_aux);
            case 16: return reinterpret_cast<void *>(stub_16_aux);
            default: return reinterpret_cast<void *>(stub_m_aux);
        }
    }
public:
    explicit interpreter(elab_environment const & env, options const & opts, name const & fn) : m_env(env), m_opts(opts) {
        m_prefer_native = opts.get_bool(*g_interpreter_prefer_native, LEAN_DEFAULT_INTERPRETER_PREFER_NATIVE);
        auto const & cfg = sinter_env_config::get();
        if (m_prefer_native && !cfg.m_disabled && (cfg.m_override || !sinter_background(fn)))
            m_sinter.emplace(env, fn, cfg);
    }

    static object * sinter_signature(obj_arg fn) {
        if (!g_interpreter) { dec(fn); return box(0); }
        return lean_ir_find_env_decl(g_interpreter->m_env.to_obj_arg(), fn);
    }

    interpreter(interpreter const &) = delete;

    ~interpreter() {
        for (auto& it: m_constant_cache) {
            auto e = it.second;
            if (!e.m_is_scalar) {
                dec(e.m_val.m_obj);
            }
        }
    }

    /** A variant of `call` designed for external uses.
     *  * takes (owned) `object *`s instead of `arg`s.
     *  * supports under- and over-application.
     *  * supports "calling" (evaluating) nullary constants. */
    object * call_boxed(name const & fn, unsigned n, object ** args) {
        const symbol_cache_entry& e = lookup_symbol(fn);
        unsigned arity = decl_params(e.m_decl).size();
        object * r;
        if (arity == 0) {
            type t = decl_type(e.m_decl);
            r = box_t(load(fn, t), t);
            if (!type_is_scalar(t)) {
                inc(r);
            }
        } else {
            // First allocate a closure with zero fixed parameters. This is slightly wasteful in the under-application
            // case, but simpler to handle.
            if (e.m_native.m_addr) {
                // `lookup_symbol` always prefers the boxed version for compiled functions, so nothing to do here
                r = alloc_closure(e.m_native.m_addr, arity, 0);
            } else {
                // `lookup_symbol` does not prefer the boxed version for interpreted functions, so check manually.
                decl d = e.m_decl;
                if (option_ref<decl> d_boxed = find_ir_decl_boxed(m_env, fn)) {
                    d = *d_boxed.get();
                }
                r = mk_stub_closure(d, 0, nullptr);
            }
        }
        if (n > 0) {
            r = apply_n(r, n, args);
        }
        return r;
    }

    uint32 run_main(list_ref<string_ref> const & args) {
        decl d = get_decl("main");
        array_ref<param> const & params = decl_params(d);
        buffer<object *> call_args;
        if (params.size() == 2) { // List String -> IO _
            call_args.push_back(args.to_obj_arg());
        } else { // IO _
            lean_assert(params.size() == 1);
        }
        object * w = io_mk_world();
        call_args.push_back(w);
        w = call_boxed("main", call_args.size(), &call_args[0]);
        if (io_result_is_ok(w)) {
            int ret = 0;
            lean::expr ret_ty = m_env.get("main").get_type();
            if (is_arrow(ret_ty)) {
                ret_ty = binding_body(ret_ty);
            }
            // `IO UInt32` or `IO (P)Unit`
            if (is_const(app_arg(ret_ty), get_uint32_name())) {
                ret = unbox_uint32(io_result_get_value(w));
            }
            dec_ref(w);
            return ret;
        } else {
            io_result_show_error(w);
            dec_ref(w);
            return 1;
        }
    }

    object * run_init(name const & decl, name const & init_decl) {
        try {
            object * args[] = { io_mk_world() };
            object * r = call_boxed(init_decl, 1, args);
            if (io_result_is_ok(r)) {
                object * o = io_result_get_value(r);
                mark_persistent(o);
                dec_ref(r);
                const symbol_cache_entry& e = lookup_symbol(decl);
                if (e.m_native.m_addr) {
                    *((object **)e.m_native.m_addr) = o;
                } else {
                    g_init_globals->insert({ decl, o });
                }
                return lean_io_result_mk_ok(box(0));
            } else {
                return r;
            }
        } catch (exception & ex) {
            return io_result_mk_error(ex.what());
        }
    }
};

#ifdef LEAN_IR_TIER0
/* Baseline tier. One pass over the IR body copies a stencil for every instruction and patches
   in slots, constants and targets (see `Sinter/Jit/DeegenStencils.lean`). There is no register
   allocation: every variable has a slot in the machine frame and moves through `rax`.

   Code belongs to a persistent declaration and is shared between environments, so it may only
   contain addresses that do not depend on one. A call is bound directly to a primitive or a
   native symbol, which are resolved per process. Every other call names its function, and
   the running interpreter looks it up exactly as `call` and `load` would. */
class tier0_compiler {
    using stencil = tier0::stencil;
    using label = tier0::assembler::label;
    interpreter & m_interp;
    decl const & m_decl;
    tier0::assembler m_asm;
    size_t m_vars;      // IR variables, one slot each
    size_t m_frame;     // bytes below the saved registers
    label m_loop = 0;   // behind the prologue, target of self tail calls
    struct join { size_t id; label target; fn_body const * body; };
    std::vector<join> m_joins;
    struct slow_path { label entry, done; size_t count; bool inc; };
    std::vector<slow_path> m_slow;

    static constexpr size_t max_vars = 512, max_args = 16, max_depth = 512;
    static constexpr unsigned header = 8; // of a Lean object

    [[noreturn]] static void decline() { throw tier0::unsupported{}; }

    // ---- host entries -------------------------------------------------------------------

    static uint64 bits(value v) { return std::bit_cast<uint64>(v); }
    static uint64 bits(object * o) { return reinterpret_cast<uint64>(o); }

    static uint64 h_call(interpreter * in, object * fn, value const * args, size_t n) {
        return bits(in->call_core(TO_REF(name, fn), n, [&](size_t i) { return args[i]; }));
    }
    static uint64 h_load(interpreter * in, object * fn, type t) { return bits(in->load(TO_REF(name, fn), t)); }
    static object * h_pap(interpreter * in, object * fn, object ** args, size_t n) {
        return in->mk_pap(TO_REF(name, fn), n, args);
    }
    static object * h_apply(object * f, size_t n, object ** args) { return apply_n(f, n, args); }
    static object * h_alloc(size_t tag, size_t size, size_t ssize) { return alloc_cnstr(tag, size, ssize); }
    static object * h_reset(object * o, size_t n) {
        if (!is_exclusive(o)) { dec_ref(o); return box(0); }
        for (size_t i = 0; i < n; ++i) cnstr_release(o, i);
        return o;
    }
    static object * h_box(uint64 v, type t) { return box_t(value(v), t); }
    static uint64 h_unbox(object * o, type t) { return bits(unbox_t(o, t)); }
    static uint64 h_unbox_owned(object * o, type t) { uint64 r = h_unbox(o, t); dec(o); return r; }
    static void h_inc(object * o, size_t n) { inc(o, n); }
    static void h_dec_cold(object * o) { lean_dec_ref_cold(o); }
    static void h_delete(object * o) { lean_del_object(o); }
    static void h_incomplete() { throw exception("incomplete case"); }
    static void h_unreachable() { throw exception("unreachable code"); }
    /* Once per iteration of a self tail call. The slots grow downwards from `args`. Returns
       whether the optimizing tier has taken over and left the result of the loop in `out`. */
    static uint64 h_backedge(interpreter * in, value const * args, value * out) {
        in->check_system();
        auto * jit = in->get_frame().m_jit;
        if (!jit || !jit->pending()) return false;
        void * target = in->tick_sinter(jit);
        if (!target) return false;
        size_t n = decl_params(jit->ir()).size();
        for (size_t i = 0; i < n; ++i) in->m_arg_stack[in->get_frame().m_arg_bp + i] = args[-static_cast<ptrdiff_t>(i)];
        *out = in->invoke_sinter(*jit, target);
        return true;
    }

    enum host : unsigned {
        call, load, pap, apply, alloc, reset, box_any, unbox_any, unbox_owned, inc_cold, dec_cold,
        del, incomplete, unreachable, backedge
    };
public:
    static void const * const * entries() {
        static void const * const table[] = {
            (void *)h_call, (void *)h_load, (void *)h_pap, (void *)h_apply, (void *)h_alloc,
            (void *)h_reset, (void *)h_box, (void *)h_unbox, (void *)h_unbox_owned, (void *)h_inc,
            (void *)h_dec_cold, (void *)h_delete, (void *)h_incomplete, (void *)h_unreachable,
            (void *)h_backedge
        };
        static_assert(std::size(table) == backedge + 1);
        return table;
    }
private:
    // The implementation of a primitive, taking its IR arguments in registers.
    template<size_t K>
    static uint64 prim(uint64 a, uint64 b, uint64 c, uint64 d) {
        uint64 v[] = {a, b, c, d};
        return bits(interpreter::eval_prim(static_cast<prim_kind>(K), [&](size_t i) { return value(v[i]); }));
    }
    template<size_t... K>
    static void * prim_entry(prim_kind k, std::index_sequence<K...>) {
        static void * const table[] = { nullptr, (void *)prim<K + 1>... };
        return table[static_cast<size_t>(k)];
    }
    static void * prim_entry(prim_kind k) {
        return prim_entry(k, std::make_index_sequence<static_cast<size_t>(prim_kind::int_mul)>{});
    }

    // ---- operands -----------------------------------------------------------------------

    static constexpr stencil load_reg[] = {
        tier0::st::load_rdi, tier0::st::load_rsi, tier0::st::load_rdx,
        tier0::st::load_rcx, tier0::st::load_r8, tier0::st::load_r9 };
    static constexpr stencil imm_reg[] = {
        tier0::st::imm_rdi, tier0::st::imm_rsi, tier0::st::imm_rdx,
        tier0::st::imm_rcx, tier0::st::imm_r8, tier0::st::imm_r9 };
    enum : unsigned { rdi, rsi, rdx, rcx, r8, r9 };

    static uint64 slot(size_t i) { return static_cast<uint64>(-static_cast<int64_t>(24 + 8 * i)); }
    size_t var(var_id const & v) {
        size_t i = v.is_small() ? v.get_small_value() : 0;
        if (!i || i > m_vars) decline();
        return i - 1;
    }
    // Outgoing vectors ascend in memory, so element 0 takes the last slot.
    size_t out(size_t i) const { return m_vars + max_args - 1 - i; }
    static size_t small(nat const & n, size_t limit = 1 << 16) {
        if (!n.is_small() || n.get_small_value() >= limit) decline();
        return n.get_small_value();
    }
    // The code refers to it without owning it.
    static uint64 pinned(object * o) {
        if (!lean_is_scalar(o) && !lean_is_persistent(o)) decline();
        return bits(o);
    }

    void load_rax(size_t i) { m_asm.put(tier0::st::load_rax, slot(i)); }
    void store_rax(size_t i) { m_asm.put(tier0::st::store_rax, slot(i)); }
    void load_arg(arg const & a) {
        if (arg_is_irrelevant(a)) m_asm.put(tier0::st::imm_rax, bits(box(0)));
        else load_rax(var(arg_var_id(a)));
    }
    void load_arg(unsigned reg, arg const & a) {
        if (arg_is_irrelevant(a)) m_asm.put(imm_reg[reg], bits(box(0)));
        else m_asm.put(load_reg[reg], slot(var(arg_var_id(a))));
    }
    void imm(unsigned reg, uint64 v) { m_asm.put(imm_reg[reg], v); }
    void host_call(host h) { m_asm.put(tier0::st::call_host, 8 * h); }

    /* Write the arguments to the outgoing vector. */
    void vector(array_ref<arg> const & args) {
        if (args.size() > max_args) decline();
        for (size_t i = 0; i < args.size(); ++i) { load_arg(args[i]); store_rax(out(i)); }
    }
    void named_call(host h, object * fn, array_ref<arg> const & args) {
        vector(args);
        m_asm.put(tier0::st::interp_rdi);
        imm(rsi, pinned(fn));
        m_asm.put(tier0::st::lea_rdx, slot(out(0)));
        imm(rcx, args.size());
        host_call(h);
    }

    // ---- reference counts ---------------------------------------------------------------

    void count(size_t n, bool inc) { // object in rdi
        if (!n) return;
        slow_path p{m_asm.fresh(), m_asm.fresh(), n, inc};
        if (inc) m_asm.branch(tier0::st::inc, p.entry, n);
        else m_asm.branch(tier0::st::dec, p.entry);
        m_asm.bind(p.done);
        m_slow.push_back(p);
    }
    void slow_paths() {
        for (auto const & p : m_slow) {
            m_asm.bind(p.entry);
            // `inc` has just tested the count, `dec` has compared it with one.
            if (!p.inc) m_asm.put(tier0::st::test_eax);
            m_asm.branch(tier0::st::je, p.done);
            if (p.inc) imm(rsi, p.count);
            host_call(p.inc ? inc_cold : dec_cold);
            m_asm.branch(tier0::st::jmp, p.done);
        }
    }

    // ---- expressions, leaving the value in rax ------------------------------------------

    static stencil const & field_load(type t) {
        switch (t) {
        case type::UInt8: return tier0::st::field8;
        case type::UInt16: return tier0::st::field16;
        case type::UInt32: case type::Float32: return tier0::st::field32;
        case type::UInt64: case type::Float: return tier0::st::field64;
        default: decline();
        }
    }
    static stencil const & field_store(type t) {
        switch (t) {
        case type::UInt8: return tier0::st::set8;
        case type::UInt16: return tier0::st::set16;
        case type::UInt32: case type::Float32: return tier0::st::set32;
        case type::UInt64: case type::Float: return tier0::st::set64;
        default: decline();
        }
    }
    static bool immediate(type t) { return t == type::UInt8 || t == type::UInt16 || t == type::UInt32; }
    static void storable(type t) { if (t == type::Struct || t == type::Union) decline(); }

    void new_ctor(ctor_info const & i) {
        imm(rdi, small(ctor_info_tag(i), 256));
        imm(rsi, small(ctor_info_size(i), 256));
        imm(rdx, small(ctor_info_usize(i), 256) * sizeof(void *) + small(ctor_info_ssize(i), 2048));
        host_call(alloc);
    }
    void fill(array_ref<arg> const & args) {
        for (size_t i = 0; i < args.size(); ++i) {
            load_arg(rcx, args[i]);
            m_asm.put(tier0::st::set64, header + 8 * i);
        }
    }
    static bool no_data(ctor_info const & i) {
        return !small(ctor_info_size(i)) && !small(ctor_info_usize(i)) && !small(ctor_info_ssize(i));
    }

    /* Only what the first run or another environment has looked up. Resolving the rest would
       cost more than running most functions, and they may never be called. */
    interpreter::symbol_cache_entry const * resolve(name const & fn) {
        if (m_interp.m_symbol_ptr_cache) {
            lean_object * k = fn.raw();
            auto const & c = m_interp.m_symbol_ptr_cache[
                (reinterpret_cast<size_t>(k) >> 4) & (interpreter::symbol_ptr_cache_size - 1)];
            if (c.m_key == k) return c.m_val;
        }
        {
            std::shared_lock<std::shared_mutex> lock(*g_native_symbol_cache_mutex);
            auto it = g_native_symbol_cache->find(fn);
            if (it == g_native_symbol_cache->end() ||
                (!it->second.m_addr && it->second.m_prim == prim_kind::none)) return nullptr;
        }
        return &m_interp.lookup_symbol(fn);
    }

    void constant(name const & fn, type t) {
        auto const * e = resolve(fn);
        if (e && e->m_native.m_addr) {
            m_asm.put(tier0::st::imm_rax, reinterpret_cast<uint64>(e->m_native.m_addr));
            storable(t);
            m_asm.put(type_is_scalar(t) && t != type::USize ? field_load(t) : tier0::st::field64, 0);
            return;
        }
        m_asm.put(tier0::st::interp_rdi);
        imm(rsi, pinned(fn.raw()));
        imm(rdx, static_cast<uint64>(t));
        host_call(load);
    }

    void direct_call(interpreter::symbol_cache_entry const & e, array_ref<arg> const & args) {
        auto const & ps = decl_params(e.m_decl);
        type result = decl_type(e.m_decl);
        storable(result);
        if (ps.size() != args.size()) decline();
        bool boxed = e.m_native.m_boxed, staged = false;
        for (auto const & p : ps) {
            storable(param_type(p));
            staged |= type_is_scalar(param_type(p)) || (boxed && param_borrow(p));
        }
        if (type_is_scalar(result) && !boxed) decline();
        // Boxing and counting use the argument registers, so do that first.
        if (staged)
            for (size_t i = 0; i < args.size(); ++i) {
                type t = param_type(ps[i]);
                if (!type_is_scalar(t)) {
                    load_arg(args[i]);
                    store_rax(out(i));
                    // The boxed wrapper consumes what the IR only lends.
                    if (boxed && param_borrow(ps[i])) { m_asm.put(tier0::st::rax_rdi); count(1, true); }
                    continue;
                }
                if (immediate(t)) { load_arg(args[i]); m_asm.put(tier0::st::box); }
                else { load_arg(rdi, args[i]); imm(rsi, static_cast<uint64>(t)); host_call(box_any); }
                store_rax(out(i));
            }
        for (size_t i = 6; i < args.size(); ++i) {
            if (staged) load_rax(out(i)); else load_arg(args[i]);
            m_asm.put(tier0::st::store_rax, -static_cast<int64_t>(16 + m_frame) + 8 * static_cast<int64_t>(i - 6));
        }
        for (size_t i = 0; i < args.size() && i < 6; ++i) {
            if (staged) m_asm.put(load_reg[i], slot(out(i))); else load_arg(i, args[i]);
        }
        m_asm.put(tier0::st::call_abs, reinterpret_cast<uint64>(e.m_native.m_addr));
        if (!type_is_scalar(result)) return;
        if (immediate(result)) { m_asm.put(tier0::st::unbox); return; }
        m_asm.put(tier0::st::rax_rdi);
        imm(rsi, static_cast<uint64>(result));
        host_call(unbox_owned);
    }

    void application(name const & fn, array_ref<arg> const & args) {
        auto const * e = resolve(fn);
        if (e && e->m_native.m_prim != prim_kind::none && args.size() <= 4) {
            for (size_t i = 0; i < args.size(); ++i) load_arg(i, args[i]);
            m_asm.put(tier0::st::call_abs, reinterpret_cast<uint64>(prim_entry(e->m_native.m_prim)));
        } else if (e && e->m_native.m_prim == prim_kind::none && e->m_native.m_addr && args.size() <= max_args) {
            direct_call(*e, args);
        } else {
            named_call(call, fn.raw(), args);
        }
    }

    void literal(lit_val const & l, type t) {
        if (lit_val_tag(l) == lit_val_kind::Str) {
            m_asm.put(tier0::st::imm_rax, pinned(lit_val_str(l).raw()));
            return;
        }
        nat const & n = lit_val_num(l);
        value v;
        switch (t) {
        case type::Float: lean_inc(n.raw()); v = value::from_float(lean_float_of_nat(n.raw())); break;
        case type::Float32: lean_inc(n.raw()); v = value::from_float32(lean_float32_of_nat(n.raw())); break;
        case type::UInt8: case type::UInt16: case type::UInt32: case type::USize:
            v = lean_usize_of_nat(n.raw()); break;
        case type::UInt64: v = lean_uint64_of_nat(n.raw()); break;
        case type::Object: case type::Tagged: case type::TObject: v = uint64(pinned(n.raw())); break;
        default: decline();
        }
        m_asm.put(tier0::st::imm_rax, bits(v));
    }

    void rhs(expr const & e, type t) {
        switch (expr_tag(e)) {
        case expr_kind::Ctor: {
            auto const & i = expr_ctor_info(e);
            if (no_data(i)) { m_asm.put(tier0::st::imm_rax, bits(box(small(ctor_info_tag(i))))); return; }
            if (expr_ctor_args(e).size() > small(ctor_info_size(i))) decline();
            new_ctor(i);
            fill(expr_ctor_args(e));
            return;
        }
        case expr_kind::Reset:
            m_asm.put(tier0::st::load_rdi, slot(var(expr_reset_obj(e))));
            imm(rsi, small(expr_reset_num_objs(e), 256));
            host_call(reset);
            return;
        case expr_kind::Reuse: {
            auto const & i = expr_reuse_ctor(e);
            if (no_data(i) || expr_reuse_args(e).size() > small(ctor_info_size(i))) decline();
            label fresh = m_asm.fresh(), write = m_asm.fresh();
            load_rax(var(expr_reuse_obj(e)));
            m_asm.put(tier0::st::test_tagged);
            m_asm.branch(tier0::st::jne, fresh);
            if (expr_reuse_update_header(e)) {
                imm(rcx, small(ctor_info_tag(i), 256));
                m_asm.put(tier0::st::set8, 7);
            }
            m_asm.branch(tier0::st::jmp, write);
            m_asm.bind(fresh);
            new_ctor(i);
            m_asm.bind(write);
            fill(expr_reuse_args(e));
            return;
        }
        case expr_kind::Proj:
            load_rax(var(expr_proj_obj(e)));
            m_asm.put(tier0::st::field64, header + 8 * small(expr_proj_idx(e), 4096));
            return;
        case expr_kind::UProj:
            load_rax(var(expr_uproj_obj(e)));
            m_asm.put(tier0::st::field64, header + 8 * small(expr_uproj_idx(e), 4096));
            return;
        case expr_kind::SProj:
            load_rax(var(expr_sproj_obj(e)));
            m_asm.put(field_load(t), header + 8 * small(expr_sproj_idx(e), 4096) + small(expr_sproj_offset(e)));
            return;
        case expr_kind::FAp:
            if (expr_fap_args(e).size()) application(expr_fap_fun(e), expr_fap_args(e));
            else constant(expr_fap_fun(e), t);
            return;
        case expr_kind::PAp:
            named_call(pap, expr_pap_fun(e).raw(), expr_pap_args(e));
            return;
        case expr_kind::Ap:
            vector(expr_ap_args(e));
            m_asm.put(tier0::st::load_rdi, slot(var(expr_ap_fun(e))));
            imm(rsi, expr_ap_args(e).size());
            m_asm.put(tier0::st::lea_rdx, slot(out(0)));
            host_call(apply);
            return;
        case expr_kind::Box: {
            type u = expr_box_type(e);
            storable(u);
            size_t x = var(expr_box_obj(e));
            if (!type_is_scalar(u)) { load_rax(x); return; }
            if (immediate(u)) { load_rax(x); m_asm.put(tier0::st::box); return; }
            m_asm.put(tier0::st::load_rdi, slot(x));
            imm(rsi, static_cast<uint64>(u));
            host_call(box_any);
            return;
        }
        case expr_kind::Unbox: {
            if (!type_is_scalar(t)) decline();
            storable(t);
            size_t x = var(expr_unbox_obj(e));
            if (immediate(t)) { load_rax(x); m_asm.put(tier0::st::unbox); return; }
            m_asm.put(tier0::st::load_rdi, slot(x));
            imm(rsi, static_cast<uint64>(t));
            host_call(unbox_any);
            return;
        }
        case expr_kind::Lit:
            literal(expr_lit_val(e), t);
            return;
        case expr_kind::IsShared:
            m_asm.put(tier0::st::load_rdi, slot(var(expr_is_shared_obj(e))));
            m_asm.put(tier0::st::shared);
            return;
        case expr_kind::IsTaggedPtr:
            decline();
        }
        decline();
    }

    // ---- bodies -------------------------------------------------------------------------

    /* `f ys` in tail position of `f`. As in `eval_body`, read every argument before writing a
       parameter. */
    void tail_call(array_ref<arg> const & args) {
        vector(args);
        for (size_t i = 0; i < args.size(); ++i) { load_rax(out(i)); store_rax(i); }
        m_asm.put(tier0::st::interp_rdi);
        m_asm.put(tier0::st::lea_rsi, slot(0));
        m_asm.put(tier0::st::lea_rdx, slot(out(0)));
        host_call(backedge);
        m_asm.put(tier0::st::test_eax);
        m_asm.branch(tier0::st::je, m_loop);
        load_rax(out(0));
        m_asm.put(tier0::st::leave);
    }

    void cases(fn_body const & b, unsigned depth) {
        auto const & alts = fn_body_case_alts(b);
        load_rax(var(fn_body_case_var(b)));
        if (!type_is_scalar(fn_body_case_var_type(b))) m_asm.put(tier0::st::tag);
        std::vector<std::pair<label, fn_body const *>> arms;
        fn_body const * otherwise = nullptr;
        for (alt_core const & a : alts) {
            if (alt_core_tag(a) == alt_core_kind::Default) { otherwise = &alt_core_default_cont(a); break; }
            m_asm.put(tier0::st::cmp_eax, small(ctor_info_tag(alt_core_ctor_info(a))));
            arms.emplace_back(m_asm.fresh(), &alt_core_ctor_cont(a));
            m_asm.branch(tier0::st::je, arms.back().first);
        }
        if (otherwise) body(*otherwise, depth + 1);
        else host_call(incomplete);
        for (auto const & [l, k] : arms) { m_asm.bind(l); body(*k, depth + 1); }
    }

    void body(fn_body const & b0, unsigned depth) {
        if (depth > max_depth) decline();
        size_t scope = m_joins.size();
        fn_body const * b = &b0;
        for (bool done = false; !done;) {
            switch (fn_body_tag(*b)) {
            case fn_body_kind::VDecl: {
                expr const & e = fn_body_vdecl_expr(*b);
                fn_body const & k = fn_body_vdecl_cont(*b);
                if (fn_body_tag(k) == fn_body_kind::Ret && expr_tag(e) == expr_kind::FAp &&
                    !arg_is_irrelevant(fn_body_ret_arg(k)) &&
                    arg_var_id(fn_body_ret_arg(k)) == fn_body_vdecl_var(*b) &&
                    expr_fap_fun(e) == decl_fun_id(m_decl) &&
                    expr_fap_args(e).size() == decl_params(m_decl).size()) {
                    tail_call(expr_fap_args(e));
                    done = true;
                    break;
                }
                rhs(e, fn_body_vdecl_type(*b));
                store_rax(var(fn_body_vdecl_var(*b)));
                b = &k;
                break;
            }
            case fn_body_kind::JDecl:
                m_joins.push_back({small(fn_body_jdecl_id(*b)), m_asm.fresh(), b});
                b = &fn_body_jdecl_cont(*b);
                break;
            case fn_body_kind::Set:
                load_rax(var(fn_body_set_var(*b)));
                load_arg(rcx, fn_body_set_arg(*b));
                m_asm.put(tier0::st::set64, header + 8 * small(fn_body_set_idx(*b), 4096));
                b = &fn_body_set_cont(*b);
                break;
            case fn_body_kind::SetTag:
                load_rax(var(fn_body_set_tag_var(*b)));
                imm(rcx, small(fn_body_set_tag_cidx(*b), 256));
                m_asm.put(tier0::st::set8, 7);
                b = &fn_body_set_tag_cont(*b);
                break;
            case fn_body_kind::USet:
                load_rax(var(fn_body_uset_target(*b)));
                m_asm.put(tier0::st::load_rcx, slot(var(fn_body_uset_source(*b))));
                m_asm.put(tier0::st::set64, header + 8 * small(fn_body_uset_idx(*b), 4096));
                b = &fn_body_uset_cont(*b);
                break;
            case fn_body_kind::SSet:
                load_rax(var(fn_body_sset_target(*b)));
                m_asm.put(tier0::st::load_rcx, slot(var(fn_body_sset_source(*b))));
                m_asm.put(field_store(fn_body_sset_type(*b)),
                          header + 8 * small(fn_body_sset_idx(*b), 4096) + small(fn_body_sset_offset(*b)));
                b = &fn_body_sset_cont(*b);
                break;
            case fn_body_kind::Inc:
                m_asm.put(tier0::st::load_rdi, slot(var(fn_body_inc_var(*b))));
                count(small(fn_body_inc_val(*b)), true);
                b = &fn_body_inc_cont(*b);
                break;
            case fn_body_kind::Dec:
                for (size_t i = small(fn_body_dec_val(*b), 16); i; --i) {
                    m_asm.put(tier0::st::load_rdi, slot(var(fn_body_dec_var(*b))));
                    count(1, false);
                }
                b = &fn_body_dec_cont(*b);
                break;
            case fn_body_kind::Del:
                m_asm.put(tier0::st::load_rdi, slot(var(fn_body_del_var(*b))));
                host_call(del);
                b = &fn_body_del_cont(*b);
                break;
            case fn_body_kind::Case:
                cases(*b, depth);
                done = true;
                break;
            case fn_body_kind::Ret:
                load_arg(fn_body_ret_arg(*b));
                m_asm.put(tier0::st::leave);
                done = true;
                break;
            case fn_body_kind::Jmp: {
                size_t id = small(fn_body_jmp_jp(*b)), i = m_joins.size();
                while (i && m_joins[i-1].id != id) --i;
                if (!i) decline();
                auto const & j = m_joins[i-1];
                auto const & ps = fn_body_jdecl_params(*j.body);
                auto const & args = fn_body_jmp_args(*b);
                if (ps.size() != args.size()) decline();
                for (size_t k = 0; k < ps.size(); ++k) { load_arg(args[k]); store_rax(var(param_var(ps[k]))); }
                m_asm.branch(tier0::st::jmp, j.target);
                done = true;
                break;
            }
            case fn_body_kind::Unreachable:
                host_call(unreachable);
                done = true;
                break;
            }
        }
        // A join point sees only those declared before it.
        while (m_joins.size() > scope) {
            auto j = m_joins.back();
            m_joins.pop_back();
            m_asm.bind(j.target);
            body(fn_body_jdecl_body(*j.body), depth + 1);
        }
    }

    tier0_compiler(interpreter & in, decl const & d) : m_interp(in), m_decl(d) {
        m_vars = small(decl_max_var(d), max_vars + 1);
        if (m_vars < decl_params(d).size() || decl_params(d).size() > max_args) decline();
        // Locals, the outgoing vector, and the stack arguments of a native call.
        m_frame = (8 * (m_vars + max_args + (max_args - 6)) + 15) & ~size_t(15);
    }

public:
    static void * compile(interpreter & in, decl const & d, size_t & size) {
        static tier0::arena & memory = *new tier0::arena(); // generated code can outlive static destructors
        try {
            tier0_compiler c(in, d);
            c.m_asm.put(tier0::st::enter, c.m_frame);
            for (size_t i = 0; i < decl_params(d).size(); ++i) {
                c.m_asm.put(tier0::st::arg, 8 * i);
                c.store_rax(i);
            }
            c.m_loop = c.m_asm.fresh();
            c.m_asm.bind(c.m_loop);
            c.body(decl_fun_body(d), 0);
            c.slow_paths();
            c.m_asm.link();
            size = c.m_asm.size();
            return memory.publish(c.m_asm.code());
        } catch (...) {
            // Unsupported, or a symbol this environment cannot resolve. Interpreting reports it.
            return nullptr;
        }
    }
};

void * interpreter::tier0(sinter_meta_cache::entry & e) {
    using entry = sinter_meta_cache::entry;
    auto state = e.m_tier0.load(std::memory_order_acquire);
    if (LEAN_LIKELY(state == entry::t0_ready)) return e.m_tier0_code;
    if (state >= entry::t0_busy || !e.m_shared) return nullptr;
    uint8_t next = state == entry::t0_new ? entry::t0_seen : entry::t0_busy;
    if (!e.m_tier0.compare_exchange_strong(state, next, std::memory_order_acq_rel) || next != entry::t0_busy)
        return nullptr;
    auto const & cfg = sinter_env_config::get();
    void * code = nullptr;
    size_t size = 0;
    auto start = std::chrono::steady_clock::now();
    if (cfg.m_tier0 && tier0::arena::available()) code = tier0_compiler::compile(*this, e.ir(), size);
    if (cfg.m_trace) {
        sstream msg;
        msg << "[ir-tier0] " << decl_fun_id(e.ir()) << (code ? " bytes=" : " declined bytes=") << size << " ns="
            << std::chrono::duration_cast<std::chrono::nanoseconds>(std::chrono::steady_clock::now() - start).count();
        fprintf(stderr, "%s\n", msg.str().c_str());
    }
    e.m_tier0_code = code;
    e.m_tier0.store(code ? entry::t0_ready : entry::t0_none, std::memory_order_release);
    return code;
}

value interpreter::run_tier0(void * code) {
    check_system();
    auto * f = reinterpret_cast<uint64 (*)(interpreter *, void const * const *, value const *)>(code);
    return std::bit_cast<value>(f(this, tier0_compiler::entries(), m_arg_stack.data() + get_frame().m_arg_bp));
}
#else
void * interpreter::tier0(sinter_meta_cache::entry &) { return nullptr; }
value interpreter::run_tier0(void *) { lean_unreachable(); }
#endif

extern "C" object * lean_decl_get_sorry_dep(object * env, object * n);

optional<name> get_sorry_dep(elab_environment const & env, name const & n) {
    return option_ref<name>(lean_decl_get_sorry_dep(env.to_obj_arg(), n.to_obj_arg())).get();
}

// The JIT can borrow initialized globals just like load(). Do not expose
// interpreter-local constant cache entries or execute initializers while
// compiling a caller, which can happen under the shared provider lock.
extern "C" LEAN_EXPORT b_lean_obj_res lean_sinter_meta_init_global(b_obj_arg fn) {
    auto it = g_init_globals->find(TO_REF(name, fn));
    return it == g_init_globals->end() ? nullptr : it->second;
}

extern "C" LEAN_EXPORT obj_res lean_sinter_meta_signature(obj_arg fn) {
    return interpreter::sinter_signature(fn);
}

object * run_boxed(elab_environment const & env, options const & opts, name const & fn, unsigned n, object **args) {
    if (optional<name> decl_with_sorry = get_sorry_dep(env, fn)) {
        throw exception(sstream() << "cannot evaluate code because '" << *decl_with_sorry
            << "' uses 'sorry' and/or contains errors");
    }
    return interpreter::with_interpreter<object *>(env, opts, fn, [&](interpreter & interp) { return interp.call_boxed(fn, n, args); });
}

uint32 run_main(elab_environment const & env, options const & opts, list_ref<string_ref> const & args) {
    return interpreter::with_interpreter<uint32>(env, opts, "main", [&](interpreter & interp) { return interp.run_main(args); });
}

/* runMain (env : Environment) (opts : Options) (args : List String) : BaseIO UInt32 */
extern "C" LEAN_EXPORT uint32_t lean_eval_main(b_obj_arg env, b_obj_arg opts, b_obj_arg args) {
    uint32 ret = run_main(TO_REF(elab_environment, env), TO_REF(options, opts), TO_REF(list_ref<string_ref>, args));
    return ret;
}

extern "C" LEAN_EXPORT object * lean_eval_const(object * env, object * opts, object * c) {
    try {
        return mk_cnstr(1, run_boxed(TO_REF(elab_environment, env), TO_REF(options, opts), TO_REF(name, c), 0, 0)).steal();
    } catch (exception & ex) {
        return mk_cnstr(0, string_ref(ex.what())).steal();
    }
}

/* runModInitCore (sym : @& String) : IO Bool */
extern "C" LEAN_EXPORT obj_res lean_run_mod_init_core(b_obj_arg  sym) {
    if (void * init = lookup_symbol_in_cur_exe(string_cstr(sym))) {
        auto init_fn = reinterpret_cast<object *(*)(uint8_t)>(init);
        uint8_t builtin = 0;
        object * r = init_fn(builtin);
        if (io_result_is_ok(r)) {
            dec_ref(r);
            return lean_io_result_mk_ok(box(true));
        } else {
            return r;
        }
    } else {
        return lean_io_result_mk_ok(box(false));
    }
}

extern "C" LEAN_EXPORT object * lean_run_init(object * env, object * opts, object * decl, object * init_decl) {
    return interpreter::with_interpreter<object *>(TO_REF(elab_environment, env), TO_REF(options, opts), TO_REF(name, decl), [&](interpreter & interp) {
        return interp.run_init(TO_REF(name, decl), TO_REF(name, init_decl));
    });
}
}

// Lock-free per-thread numeric transition hint cache for DiscrTree wide nodes.
// Callers always validate index bounds and exact key equality against the trie.
struct discr_tree_hint_slot {
    uint64_t m_key;
    uint64_t m_word;
    uint32_t m_index;
};
static thread_local discr_tree_hint_slot g_discr_tree_hints[512]{};

extern "C" LEAN_EXPORT size_t lean_discr_tree_hint_get(uint64_t key, uint64_t word) {
    auto const & s = g_discr_tree_hints[key & 511];
    return (s.m_key == key && s.m_word == word) ? static_cast<size_t>(s.m_index) : SIZE_MAX;
}

extern "C" LEAN_EXPORT obj_res lean_discr_tree_hint_set(uint64_t key, uint64_t word, size_t idx) {
    auto & s = g_discr_tree_hints[key & 511];
    s.m_key = key;
    s.m_word = word;
    s.m_index = static_cast<uint32_t>(idx);
    return box(0);
}

void initialize_ir_interpreter() {
    ir::g_interpreter_prefer_native = new name({"interpreter", "prefer_native"});
    mark_persistent(ir::g_interpreter_prefer_native->raw());
    ir::g_init_globals = new name_hash_map<object *>();
    register_bool_option(*ir::g_interpreter_prefer_native, LEAN_DEFAULT_INTERPRETER_PREFER_NATIVE, "(interpreter) whether to use precompiled code where available");
    DEBUG_CODE({
        ir::g_interpreter_call = new name({"interpreter", "call"});
        mark_persistent(ir::g_interpreter_call->raw());
        register_trace_class(*ir::g_interpreter_call);
        ir::g_interpreter_step = new name({"interpreter", "step"});
        mark_persistent(ir::g_interpreter_step->raw());
        register_trace_class(*ir::g_interpreter_step);
    });
    ir::g_native_symbol_cache = new name_hash_map<ir::native_symbol_cache_entry>();
    ir::g_non_native_modules = new name_hash_map<bool>();
    ir::g_native_symbol_cache_mutex = new std::shared_mutex();
}

void finalize_ir_interpreter() {
    ir::reset_sinter_meta();
    delete ir::g_native_symbol_cache_mutex;
    delete ir::g_native_symbol_cache;
    delete ir::g_non_native_modules;
    DEBUG_CODE({
        delete ir::g_interpreter_call;
        delete ir::g_interpreter_step;
    });
    delete ir::g_init_globals;
    delete ir::g_interpreter_prefer_native;
}
}
