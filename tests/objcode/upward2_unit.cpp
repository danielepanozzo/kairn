// The translation unit of the object-code check of the round-up interval of two limbs
// (objcode.py --upward2; docs/developer/design/upward-multi.md, rule U8). It requires the rounding
// mode upward set by kairn::upward::Scope and the options of docs/concepts/upward.md (GCC and Clang
// -frounding-math), with which objcode.py compiles it; nothing here runs. One function per kernel
// and limb type, externally visible and never inlined, that makes the kernel's operands from memory,
// calls it and stores its results, and one per array form:
//
//   kairn_objcode_upward2_kernel_K       the form of include/kairn/gen/upward2.hpp, for double
//   kairn_objcode_upward2_arrays_K       K_arrays, for the kernels that have one
//   kairn_objcode_upward2_compose_C      the composition C of gen/tests/upward2_compositions.inc:
//                                        its kernels forced inline into one function
//   kairn_objcode_upward2_float_...      the same three for float (the types of
//                                        gen/objcode_upward2.json, "types")
//
// The form is the build's (KAIRN_UPWARD_FORM, KAIRN_UPWARD_ARRAYS), which objcode.py reads from the
// names of the two marker functions. The calls are those of the runner's table,
// gen/tests/upward2_kernels.inc. extern "C" keeps the names unmangled in every object format.
#include <cstddef>

#include "kairn/upward.hpp"
#include "kairn/gen/upward2.hpp"

#define KAIRN_OBJCODE_NOINLINE __attribute__((noinline))

using namespace kairn::gen::upward;

// The forms this unit is compiled with.
#if KAIRN_UPWARD_FORM == KAIRN_UPWARD_FORM_SSE2
extern "C" KAIRN_OBJCODE_NOINLINE void kairn_objcode_upward2_form_sse2() noexcept {}
#elif KAIRN_UPWARD_FORM == KAIRN_UPWARD_FORM_NEON
extern "C" KAIRN_OBJCODE_NOINLINE void kairn_objcode_upward2_form_neon() noexcept {}
#else
extern "C" KAIRN_OBJCODE_NOINLINE void kairn_objcode_upward2_form_numbers() noexcept {}
#endif
#if KAIRN_UPWARD_ARRAYS == KAIRN_UPWARD_ARRAYS_AVX2
extern "C" KAIRN_OBJCODE_NOINLINE void kairn_objcode_upward2_arrays_form_avx2() noexcept {}
#elif KAIRN_UPWARD_ARRAYS == KAIRN_UPWARD_ARRAYS_NEON
extern "C" KAIRN_OBJCODE_NOINLINE void kairn_objcode_upward2_arrays_form_neon() noexcept {}
#else
extern "C" KAIRN_OBJCODE_NOINLINE void kairn_objcode_upward2_arrays_form_loop() noexcept {}
#endif

// --- double: kairn_objcode_upward2_kernel_K, _arrays_K, _compose_C.
#define KAIRN_UPWARD2_KERNEL(NAME, IN, OUT, ROUNDING, ...)                                                  \
    extern "C" KAIRN_OBJCODE_NOINLINE void kairn_objcode_upward2_kernel_##NAME(                             \
        [[maybe_unused]] const double* in, [[maybe_unused]] double* out, [[maybe_unused]] const bool* mi,   \
        [[maybe_unused]] bool* mo) noexcept {                                                               \
        using T [[maybe_unused]] = double;                                                                  \
        using P [[maybe_unused]] = pair<double>;                                                            \
        __VA_ARGS__                                                                                         \
    }
#define KAIRN_UPWARD2_ARRAY(NAME, READS, NUMBERS, WRITES, CALL)                                             \
    extern "C" KAIRN_OBJCODE_NOINLINE void kairn_objcode_upward2_arrays_##NAME(                             \
        [[maybe_unused]] const double* const* a, [[maybe_unused]] const double* s,                          \
        [[maybe_unused]] double* const* w, [[maybe_unused]] std::size_t n) noexcept {                       \
        CALL;                                                                                               \
    }
#include "upward2_kernels.inc"
#define KAIRN_UPWARD2_COMPOSITION(NAME, IN, OUT, ROUNDING, KERNELS, PRODUCTS, NEGATED, ...)                 \
    extern "C" KAIRN_OBJCODE_NOINLINE void kairn_objcode_upward2_##NAME(                                    \
        [[maybe_unused]] const double* in, [[maybe_unused]] double* out, [[maybe_unused]] const bool* mi,   \
        [[maybe_unused]] bool* mo) noexcept {                                                               \
        using T [[maybe_unused]] = double;                                                                  \
        using P [[maybe_unused]] = pair<double>;                                                            \
        __VA_ARGS__                                                                                         \
    }
#include "upward2_compositions.inc"
#undef KAIRN_UPWARD2_KERNEL
#undef KAIRN_UPWARD2_ARRAY
#undef KAIRN_UPWARD2_COMPOSITION

// --- float: kairn_objcode_upward2_float_kernel_K, _arrays_K, _compose_C.
#define KAIRN_UPWARD2_KERNEL(NAME, IN, OUT, ROUNDING, ...)                                                  \
    extern "C" KAIRN_OBJCODE_NOINLINE void kairn_objcode_upward2_float_kernel_##NAME(                       \
        [[maybe_unused]] const float* in, [[maybe_unused]] float* out, [[maybe_unused]] const bool* mi,     \
        [[maybe_unused]] bool* mo) noexcept {                                                               \
        using T [[maybe_unused]] = float;                                                                   \
        using P [[maybe_unused]] = pair<float>;                                                             \
        __VA_ARGS__                                                                                         \
    }
#define KAIRN_UPWARD2_ARRAY(NAME, READS, NUMBERS, WRITES, CALL)                                             \
    extern "C" KAIRN_OBJCODE_NOINLINE void kairn_objcode_upward2_float_arrays_##NAME(                       \
        [[maybe_unused]] const float* const* a, [[maybe_unused]] const float* s,                            \
        [[maybe_unused]] float* const* w, [[maybe_unused]] std::size_t n) noexcept {                        \
        CALL;                                                                                               \
    }
#include "upward2_kernels.inc"
#define KAIRN_UPWARD2_COMPOSITION(NAME, IN, OUT, ROUNDING, KERNELS, PRODUCTS, NEGATED, ...)                 \
    extern "C" KAIRN_OBJCODE_NOINLINE void kairn_objcode_upward2_float_##NAME(                              \
        [[maybe_unused]] const float* in, [[maybe_unused]] float* out, [[maybe_unused]] const bool* mi,     \
        [[maybe_unused]] bool* mo) noexcept {                                                               \
        using T [[maybe_unused]] = float;                                                                   \
        using P [[maybe_unused]] = pair<float>;                                                             \
        __VA_ARGS__                                                                                         \
    }
#include "upward2_compositions.inc"
#undef KAIRN_UPWARD2_KERNEL
#undef KAIRN_UPWARD2_ARRAY
#undef KAIRN_UPWARD2_COMPOSITION
