// The translation unit of the object-code check of the round-up interval of four limbs (objcode.py
// --upward4; docs/developer/design/upward-k.md, "C++"). It requires the rounding mode upward set by
// kairn::upward::Scope and the options of docs/concepts/upward.md (GCC and Clang -frounding-math),
// with which objcode.py compiles it; nothing here runs. One function per kernel and limb type,
// externally visible and never inlined, that makes the kernel's operands from memory, calls it and
// stores its results, and one per array form:
//
//   kairn_objcode_upward4_kernel_K       the form of include/kairn/gen/upward4.hpp, for double
//   kairn_objcode_upward4_arrays_K       K_arrays, for the kernels that have one
//   kairn_objcode_upward4_compose_C      the composition C of gen/tests/upward4_compositions.inc:
//                                        its kernels forced inline into one function
//   kairn_objcode_upward4_float_...      the same three for float (the types of
//                                        gen/objcode_upward4.json, "types")
//
// The form is the build's (KAIRN_UPWARD_FORM, KAIRN_UPWARD_ARRAYS), which objcode.py reads from the
// names of the two marker functions. The calls are those of the runner's table,
// gen/tests/upward4_kernels.inc. extern "C" keeps the names unmangled in every object format.
#include <cstddef>

#include "kairn/upward.hpp"
#include "kairn/gen/upward4.hpp"

#define KAIRN_OBJCODE_NOINLINE __attribute__((noinline))

using namespace kairn::gen::upward;

// The forms this unit is compiled with.
#if KAIRN_UPWARD_FORM == KAIRN_UPWARD_FORM_SSE2
extern "C" KAIRN_OBJCODE_NOINLINE void kairn_objcode_upward4_form_sse2() noexcept {}
#elif KAIRN_UPWARD_FORM == KAIRN_UPWARD_FORM_NEON
extern "C" KAIRN_OBJCODE_NOINLINE void kairn_objcode_upward4_form_neon() noexcept {}
#else
extern "C" KAIRN_OBJCODE_NOINLINE void kairn_objcode_upward4_form_numbers() noexcept {}
#endif
#if KAIRN_UPWARD_ARRAYS == KAIRN_UPWARD_ARRAYS_AVX2
extern "C" KAIRN_OBJCODE_NOINLINE void kairn_objcode_upward4_arrays_form_avx2() noexcept {}
#elif KAIRN_UPWARD_ARRAYS == KAIRN_UPWARD_ARRAYS_NEON
extern "C" KAIRN_OBJCODE_NOINLINE void kairn_objcode_upward4_arrays_form_neon() noexcept {}
#else
extern "C" KAIRN_OBJCODE_NOINLINE void kairn_objcode_upward4_arrays_form_loop() noexcept {}
#endif

// --- double: kairn_objcode_upward4_kernel_K, _arrays_K, _compose_C.
#define KAIRN_UPWARD4_KERNEL(NAME, IN, OUT, ROUNDING, ...)                                                  \
    extern "C" KAIRN_OBJCODE_NOINLINE void kairn_objcode_upward4_kernel_##NAME(                             \
        [[maybe_unused]] const double* in, [[maybe_unused]] double* out, [[maybe_unused]] const bool* mi,   \
        [[maybe_unused]] bool* mo) noexcept {                                                               \
        using T [[maybe_unused]] = double;                                                                  \
        using P [[maybe_unused]] = pair<double>;                                                            \
        __VA_ARGS__                                                                                         \
    }
#define KAIRN_UPWARD4_ARRAY(NAME, READS, NUMBERS, WRITES, CALL)                                             \
    extern "C" KAIRN_OBJCODE_NOINLINE void kairn_objcode_upward4_arrays_##NAME(                             \
        [[maybe_unused]] const double* const* a, [[maybe_unused]] const double* s,                          \
        [[maybe_unused]] double* const* w, [[maybe_unused]] std::size_t n) noexcept {                       \
        CALL;                                                                                               \
    }
#include "upward4_kernels.inc"
#define KAIRN_UPWARD4_COMPOSITION(NAME, IN, OUT, ROUNDING, KERNELS, PRODUCTS, NEGATED, ...)                 \
    extern "C" KAIRN_OBJCODE_NOINLINE void kairn_objcode_upward4_##NAME(                                    \
        [[maybe_unused]] const double* in, [[maybe_unused]] double* out, [[maybe_unused]] const bool* mi,   \
        [[maybe_unused]] bool* mo) noexcept {                                                               \
        using T [[maybe_unused]] = double;                                                                  \
        using P [[maybe_unused]] = pair<double>;                                                            \
        __VA_ARGS__                                                                                         \
    }
#include "upward4_compositions.inc"
#undef KAIRN_UPWARD4_KERNEL
#undef KAIRN_UPWARD4_ARRAY
#undef KAIRN_UPWARD4_COMPOSITION

// --- float: kairn_objcode_upward4_float_kernel_K, _arrays_K, _compose_C.
#define KAIRN_UPWARD4_KERNEL(NAME, IN, OUT, ROUNDING, ...)                                                  \
    extern "C" KAIRN_OBJCODE_NOINLINE void kairn_objcode_upward4_float_kernel_##NAME(                       \
        [[maybe_unused]] const float* in, [[maybe_unused]] float* out, [[maybe_unused]] const bool* mi,     \
        [[maybe_unused]] bool* mo) noexcept {                                                               \
        using T [[maybe_unused]] = float;                                                                   \
        using P [[maybe_unused]] = pair<float>;                                                             \
        __VA_ARGS__                                                                                         \
    }
#define KAIRN_UPWARD4_ARRAY(NAME, READS, NUMBERS, WRITES, CALL)                                             \
    extern "C" KAIRN_OBJCODE_NOINLINE void kairn_objcode_upward4_float_arrays_##NAME(                       \
        [[maybe_unused]] const float* const* a, [[maybe_unused]] const float* s,                            \
        [[maybe_unused]] float* const* w, [[maybe_unused]] std::size_t n) noexcept {                        \
        CALL;                                                                                               \
    }
#include "upward4_kernels.inc"
#define KAIRN_UPWARD4_COMPOSITION(NAME, IN, OUT, ROUNDING, KERNELS, PRODUCTS, NEGATED, ...)                 \
    extern "C" KAIRN_OBJCODE_NOINLINE void kairn_objcode_upward4_float_##NAME(                              \
        [[maybe_unused]] const float* in, [[maybe_unused]] float* out, [[maybe_unused]] const bool* mi,     \
        [[maybe_unused]] bool* mo) noexcept {                                                               \
        using T [[maybe_unused]] = float;                                                                   \
        using P [[maybe_unused]] = pair<float>;                                                             \
        __VA_ARGS__                                                                                         \
    }
#include "upward4_compositions.inc"
#undef KAIRN_UPWARD4_KERNEL
#undef KAIRN_UPWARD4_ARRAY
#undef KAIRN_UPWARD4_COMPOSITION
