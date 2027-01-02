/*
Copyright (c) 2026 Sinter contributors. Apache 2.0.
Code buffer and executable memory of the interpreter's baseline tier.
*/
#pragma once
#if defined(__linux__) && defined(__x86_64__) && !defined(LEAN_DEBUG)
#define LEAN_IR_TIER0
#include <cstring>
#include <mutex>
#include <utility>
#include <vector>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <unistd.h>
#include "library/ir_stencils.h"

// LLVM's unwinder. Without it an exception could not cross generated code.
extern "C" void __unw_add_dynamic_fde(uintptr_t fde) __attribute__((weak));

namespace lean::ir::tier0 {
// An operand does not fit, or the function is too large to be worth copying.
struct unsupported {};

/* Instruction bytes with labels. Everything is position independent except absolute
   operands, so the finished bytes can be copied anywhere. */
class assembler {
    std::vector<uint8_t> m_code;
    std::vector<size_t> m_labels;
    std::vector<std::pair<size_t, unsigned>> m_fixups;
    void store(size_t pos, uint64_t v, unsigned width) { std::memcpy(m_code.data() + pos, &v, width); }
public:
    static constexpr size_t max_bytes = 1 << 16;
    using label = unsigned;

    assembler() { m_code.reserve(1024); }
    size_t size() const { return m_code.size(); }
    std::vector<uint8_t> const & code() const { return m_code; }

    /* Copy the template and fill its holes in order. Returns the start of the copy. */
    size_t put(stencil const & s, uint64_t a = 0, uint64_t b = 0) {
        size_t at = m_code.size();
        if (at > max_bytes) throw unsupported{};
        // A fixed size copy of the whole slot. The tail is dropped again.
        m_code.resize(at + sizeof(s.code));
        std::memcpy(m_code.data() + at, s.code, sizeof(s.code));
        m_code.resize(at + s.size);
        if (s.holes[0].width) store(at + s.holes[0].offset, a, s.holes[0].width);
        if (s.holes[1].width) store(at + s.holes[1].offset, b, s.holes[1].width);
        return at;
    }
    label fresh() { m_labels.push_back(SIZE_MAX); return m_labels.size() - 1; }
    void bind(label l) { m_labels[l] = m_code.size(); }
    /* A stencil whose first hole is a branch displacement. */
    void branch(stencil const & s, label l, uint64_t b = 0) {
        size_t at = put(s, 0, b);
        m_fixups.emplace_back(at + s.holes[0].offset, l);
    }
    void link() {
        for (auto [pos, l] : m_fixups) store(pos, m_labels[l] - (pos + 4), 4);
    }
};

/* Process-wide executable memory. Each chunk is mapped twice, writable and executable, so no
   address is ever both. Code is never freed: another interpreter can still be running it. */
class arena {
    static constexpr size_t chunk_size = 1 << 20, max_chunks = 32;
    std::mutex m_mutex;
    uint8_t * m_write = nullptr;
    uint8_t * m_exec = nullptr;
    size_t m_used = 0, m_chunks = 0;
    pid_t m_owner = 0;

    /* One unwind entry for the chunk. Exceptions only leave code at a call, where `rbp` is the
       frame and the return address, `rbp`, `rbx` and `r12` are at fixed offsets from it. */
    static void describe(uint8_t * base) {
        static constexpr uint8_t cie[] = {
            20, 0, 0, 0,  0, 0, 0, 0,  1, 0,         // length, CIE, version, no augmentation
            1, 0x78, 16,                              // code and data alignment (1, -8), return column
            0x0c, 6, 16,                              // CFA = rbp + 16
            0x90, 1, 0x86, 2, 0x83, 3, 0x8c, 4        // rip, rbp, rbx, r12
        };
        static_assert(sizeof(cie) == 24);
        auto * p = new uint8_t[24 + 24 + 8](); // pinned with the chunk
        std::memcpy(p, cie, sizeof(cie));
        uint8_t * fde = p + 24;
        uint32_t length = 20, back = 28;
        uint64_t start = reinterpret_cast<uintptr_t>(base), size = chunk_size;
        std::memcpy(fde, &length, 4);
        std::memcpy(fde + 4, &back, 4);
        std::memcpy(fde + 8, &start, 8);
        std::memcpy(fde + 16, &size, 8);
        __unw_add_dynamic_fde(reinterpret_cast<uintptr_t>(fde));
    }

    bool grow() {
        if (m_chunks == max_chunks) return false;
        // The release sysroot predates the glibc wrapper.
        int fd = static_cast<int>(syscall(SYS_memfd_create, "lean-ir", 1u /* MFD_CLOEXEC */));
        if (fd < 0) return false;
        void * w = MAP_FAILED, * x = MAP_FAILED;
        if (ftruncate(fd, chunk_size) == 0) {
            w = mmap(nullptr, chunk_size, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
            x = mmap(nullptr, chunk_size, PROT_READ | PROT_EXEC, MAP_SHARED, fd, 0);
        }
        close(fd);
        if (w == MAP_FAILED || x == MAP_FAILED) {
            if (w != MAP_FAILED) munmap(w, chunk_size);
            if (x != MAP_FAILED) munmap(x, chunk_size);
            m_chunks = max_chunks; // not permitted here, do not ask again
            return false;
        }
        m_write = static_cast<uint8_t *>(w);
        m_exec = static_cast<uint8_t *>(x);
        m_used = 0;
        m_owner = getpid();
        ++m_chunks;
        describe(m_exec);
        return true;
    }
public:
    static bool available() { return __unw_add_dynamic_fde != nullptr; }

    void * publish(std::vector<uint8_t> const & code) {
        // After a fork another thread's lock would never be released.
        std::unique_lock<std::mutex> guard(m_mutex, std::try_to_lock);
        if (!guard || code.size() > chunk_size) return nullptr;
        // A forked child shares the chunk with its parent. Only the parent may extend it.
        if (!m_write || m_used + code.size() > chunk_size || m_owner != getpid())
            if (!grow()) return nullptr;
        std::memcpy(m_write + m_used, code.data(), code.size());
        void * r = m_exec + m_used;
        m_used = (m_used + code.size() + 15) & ~size_t(15);
        return r;
    }
};
}
#endif
