// Compositions of the kernels of the round-up interval of four limbs (include/kairn/gen/upward4.hpp,
// proved), written by hand: the tests of the barriers that the printers leave out
// (docs/developer/design/upward-k.md, "C++", "Barriers": rule U4' with _4 for _2, and U8), as
// gen/tests/upward2_compositions.inc is for two limbs. A kernel that moves, compares and selects only
// (upward_neg_4, the conversions from and to one and two limbs, the predicates) has no barrier, and
// upward_make_4 none on its outputs; each composition below gives such an output, or a value the
// program computed (a product, the negation of a product), to the kernels after it, all forced inline
// into one function, so that a compiler sees across them what it would see in a program.
//
//   KAIRN_UPWARD4_COMPOSITION(NAME, IN, OUT, ROUNDING, KERNELS, PRODUCTS, NEGATED, BODY...)
//
// NAME, IN, OUT and ROUNDING as in gen/tests/upward4_kernels.inc (in[i], out[i]: the limbs by position
// among the inputs and outputs, a state its eight limbs as stored, u0 n0 u1 n1 u2 n2 u3 n3; mo[i] the
// masks; P the pair type and T the limb type, double or float: the runner and the unit have a table
// of each); KERNELS the kernels the body calls, in order; PRODUCTS the number of multiplications the
// body computes itself (the program's own products, in the mode of the composition), NEGATED how
// many of them it negates, -(a * b). The runner gen/tests/upward4_runner.cpp
// completes them as kernels, and gen/tests/test_upward4_cxx.py (COMPOSITIONS, the same compositions run
// kernel by kernel by the interpreter) compares its lines byte for byte; tests/objcode/upward4_unit.cpp
// makes each one a function, whose fused multiply-adds, multiplications and additions objcode.py
// --upward4 compares under -ffp-contract=off, on and fast. A composition rounding to nearest
// (ROUNDING 'n': the conversion to the default type, upward_to_interval_2 of the two-limb header after
// upward_to_upward2_4, the composition the design page gives for it) runs outside a scope.

#ifndef KAIRN_UPWARD4_COMPOSITION_HELPERS
#define KAIRN_UPWARD4_COMPOSITION_HELPERS
// The state of in[0..7] and of in[8..15]: its four pairs, four pair arguments.
#define KAIRN_C4_X pair_make(in[0], in[1]), pair_make(in[2], in[3]), pair_make(in[4], in[5]), pair_make(in[6], in[7])
#define KAIRN_C4_Y pair_make(in[8], in[9]), pair_make(in[10], in[11]), pair_make(in[12], in[13]), pair_make(in[14], in[15])
// The four pairs of the state of in[I..I+7].
#define KAIRN_C4_AT(I) \
    pair_make(in[I], in[I + 1]), pair_make(in[I + 2], in[I + 3]), pair_make(in[I + 4], in[I + 5]), pair_make(in[I + 6], in[I + 7])
// A state's eight limbs to out[0..7], as stored.
#define KAIRN_C4_OUT(A, B, C, D) \
    out[0] = pair_upper(A);      \
    out[1] = pair_nlower(A);     \
    out[2] = pair_upper(B);      \
    out[3] = pair_nlower(B);     \
    out[4] = pair_upper(C);      \
    out[5] = pair_nlower(C);     \
    out[6] = pair_upper(D);      \
    out[7] = pair_nlower(D);
// The pairs a_ to d_ (an exact kernel's output) and z0_ to z3_ (the result).
#define KAIRN_C4_ABCD P a_; P b_; P c_; P d_;
#define KAIRN_C4_Z P z0_; P z1_; P z2_; P z3_;
#endif

// --- An exact kernel's output into each kernel that rounds: the negation (exchanges of lanes).
KAIRN_UPWARD4_COMPOSITION(compose_neg_add, "llllllllllllllll", "llllllll", 'u', "upward_neg_4 upward_add_4", 0, 0,
    KAIRN_C4_ABCD KAIRN_C4_Z upward_neg_4(KAIRN_C4_X, a_, b_, c_, d_);
    upward_add_4(a_, b_, c_, d_, KAIRN_C4_Y, z0_, z1_, z2_, z3_); KAIRN_C4_OUT(z0_, z1_, z2_, z3_))
KAIRN_UPWARD4_COMPOSITION(compose_neg_sub, "llllllllllllllll", "llllllll", 'u', "upward_neg_4 upward_sub_4", 0, 0,
    KAIRN_C4_ABCD KAIRN_C4_Z upward_neg_4(KAIRN_C4_X, a_, b_, c_, d_);
    upward_sub_4(KAIRN_C4_Y, a_, b_, c_, d_, z0_, z1_, z2_, z3_); KAIRN_C4_OUT(z0_, z1_, z2_, z3_))
KAIRN_UPWARD4_COMPOSITION(compose_neg_mul, "llllllllllllllll", "llllllll", 'u', "upward_neg_4 upward_mul_4", 0, 0,
    KAIRN_C4_ABCD KAIRN_C4_Z upward_neg_4(KAIRN_C4_X, a_, b_, c_, d_);
    upward_mul_4(a_, b_, c_, d_, KAIRN_C4_Y, z0_, z1_, z2_, z3_); KAIRN_C4_OUT(z0_, z1_, z2_, z3_))
KAIRN_UPWARD4_COMPOSITION(compose_neg_mul_right, "llllllllllllllll", "llllllll", 'u', "upward_neg_4 upward_mul_4", 0, 0,
    KAIRN_C4_ABCD KAIRN_C4_Z upward_neg_4(KAIRN_C4_Y, a_, b_, c_, d_);
    upward_mul_4(KAIRN_C4_X, a_, b_, c_, d_, z0_, z1_, z2_, z3_); KAIRN_C4_OUT(z0_, z1_, z2_, z3_))
KAIRN_UPWARD4_COMPOSITION(compose_neg_mul_special, "llllllllllllllll", "llllllll", 'u', "upward_neg_4 upward_mul_special_4", 0, 0,
    KAIRN_C4_ABCD KAIRN_C4_Z upward_neg_4(KAIRN_C4_X, a_, b_, c_, d_);
    upward_mul_special_4(a_, b_, c_, d_, KAIRN_C4_Y, z0_, z1_, z2_, z3_); KAIRN_C4_OUT(z0_, z1_, z2_, z3_))
KAIRN_UPWARD4_COMPOSITION(compose_neg_sqr, "llllllll", "llllllll", 'u', "upward_neg_4 upward_sqr_4", 0, 0,
    KAIRN_C4_ABCD KAIRN_C4_Z upward_neg_4(KAIRN_C4_X, a_, b_, c_, d_);
    upward_sqr_4(a_, b_, c_, d_, z0_, z1_, z2_, z3_); KAIRN_C4_OUT(z0_, z1_, z2_, z3_))
KAIRN_UPWARD4_COMPOSITION(compose_neg_add_num, "lllllllll", "llllllll", 'u', "upward_neg_4 upward_add_num_4", 0, 0,
    KAIRN_C4_ABCD KAIRN_C4_Z upward_neg_4(KAIRN_C4_X, a_, b_, c_, d_);
    upward_add_num_4(a_, b_, c_, d_, in[8], z0_, z1_, z2_, z3_); KAIRN_C4_OUT(z0_, z1_, z2_, z3_))
KAIRN_UPWARD4_COMPOSITION(compose_neg_mul_num, "lllllllll", "llllllll", 'u', "upward_neg_4 upward_mul_num_4", 0, 0,
    KAIRN_C4_ABCD KAIRN_C4_Z upward_neg_4(KAIRN_C4_X, a_, b_, c_, d_);
    upward_mul_num_4(a_, b_, c_, d_, in[8], z0_, z1_, z2_, z3_); KAIRN_C4_OUT(z0_, z1_, z2_, z3_))
KAIRN_UPWARD4_COMPOSITION(compose_neg_width, "llllllll", "l", 'u', "upward_neg_4 upward_width_4", 0, 0,
    KAIRN_C4_ABCD T w_; upward_neg_4(KAIRN_C4_X, a_, b_, c_, d_); upward_width_4(a_, b_, c_, d_, w_); out[0] = w_;)
KAIRN_UPWARD4_COMPOSITION(compose_neg_radius, "llllllll", "l", 'u', "upward_neg_4 upward_radius_4", 0, 0,
    KAIRN_C4_ABCD T r_; upward_neg_4(KAIRN_C4_X, a_, b_, c_, d_); upward_radius_4(a_, b_, c_, d_, r_); out[0] = r_;)

// --- The conversions from one and two limbs (exact moves) into the sum, the product, the square and
// the product by a number; a conversion to one and to two limbs and back into a product.
KAIRN_UPWARD4_COMPOSITION(compose_from1_add, "llllllllll", "llllllll", 'u', "upward_from_upward1_4 upward_add_4", 0, 0,
    KAIRN_C4_ABCD KAIRN_C4_Z upward_from_upward1_4(pair_make(in[0], in[1]), a_, b_, c_, d_);
    upward_add_4(a_, b_, c_, d_, KAIRN_C4_AT(2), z0_, z1_, z2_, z3_); KAIRN_C4_OUT(z0_, z1_, z2_, z3_))
KAIRN_UPWARD4_COMPOSITION(compose_from1_mul, "llllllllll", "llllllll", 'u', "upward_from_upward1_4 upward_mul_4", 0, 0,
    KAIRN_C4_ABCD KAIRN_C4_Z upward_from_upward1_4(pair_make(in[8], in[9]), a_, b_, c_, d_);
    upward_mul_4(KAIRN_C4_X, a_, b_, c_, d_, z0_, z1_, z2_, z3_); KAIRN_C4_OUT(z0_, z1_, z2_, z3_))
KAIRN_UPWARD4_COMPOSITION(compose_from1_sqr, "ll", "llllllll", 'u', "upward_from_upward1_4 upward_sqr_4", 0, 0,
    KAIRN_C4_ABCD KAIRN_C4_Z upward_from_upward1_4(pair_make(in[0], in[1]), a_, b_, c_, d_);
    upward_sqr_4(a_, b_, c_, d_, z0_, z1_, z2_, z3_); KAIRN_C4_OUT(z0_, z1_, z2_, z3_))
KAIRN_UPWARD4_COMPOSITION(compose_from1_mul_num, "lll", "llllllll", 'u', "upward_from_upward1_4 upward_mul_num_4", 0, 0,
    KAIRN_C4_ABCD KAIRN_C4_Z upward_from_upward1_4(pair_make(in[0], in[1]), a_, b_, c_, d_);
    upward_mul_num_4(a_, b_, c_, d_, in[2], z0_, z1_, z2_, z3_); KAIRN_C4_OUT(z0_, z1_, z2_, z3_))
KAIRN_UPWARD4_COMPOSITION(compose_from2_add, "llllllllllll", "llllllll", 'u', "upward_from_upward2_4 upward_add_4", 0, 0,
    KAIRN_C4_ABCD KAIRN_C4_Z upward_from_upward2_4(pair_make(in[0], in[1]), pair_make(in[2], in[3]), a_, b_, c_, d_);
    upward_add_4(a_, b_, c_, d_, KAIRN_C4_AT(4), z0_, z1_, z2_, z3_); KAIRN_C4_OUT(z0_, z1_, z2_, z3_))
KAIRN_UPWARD4_COMPOSITION(compose_from2_mul, "llllllllllll", "llllllll", 'u', "upward_from_upward2_4 upward_mul_4", 0, 0,
    KAIRN_C4_ABCD KAIRN_C4_Z upward_from_upward2_4(pair_make(in[8], in[9]), pair_make(in[10], in[11]), a_, b_, c_, d_);
    upward_mul_4(KAIRN_C4_X, a_, b_, c_, d_, z0_, z1_, z2_, z3_); KAIRN_C4_OUT(z0_, z1_, z2_, z3_))
KAIRN_UPWARD4_COMPOSITION(compose_from2_sqr, "llll", "llllllll", 'u', "upward_from_upward2_4 upward_sqr_4", 0, 0,
    KAIRN_C4_ABCD KAIRN_C4_Z upward_from_upward2_4(pair_make(in[0], in[1]), pair_make(in[2], in[3]), a_, b_, c_, d_);
    upward_sqr_4(a_, b_, c_, d_, z0_, z1_, z2_, z3_); KAIRN_C4_OUT(z0_, z1_, z2_, z3_))
KAIRN_UPWARD4_COMPOSITION(compose_from2_mul_num, "lllll", "llllllll", 'u', "upward_from_upward2_4 upward_mul_num_4", 0, 0,
    KAIRN_C4_ABCD KAIRN_C4_Z upward_from_upward2_4(pair_make(in[0], in[1]), pair_make(in[2], in[3]), a_, b_, c_, d_);
    upward_mul_num_4(a_, b_, c_, d_, in[4], z0_, z1_, z2_, z3_); KAIRN_C4_OUT(z0_, z1_, z2_, z3_))
KAIRN_UPWARD4_COMPOSITION(compose_to1_from1_mul, "llllllllllllllll", "llllllll", 'u',
                          "upward_to_upward1_4 upward_from_upward1_4 upward_mul_4", 0, 0,
    KAIRN_C4_ABCD KAIRN_C4_Z P o_; upward_to_upward1_4(KAIRN_C4_X, o_); upward_from_upward1_4(o_, a_, b_, c_, d_);
    upward_mul_4(a_, b_, c_, d_, KAIRN_C4_Y, z0_, z1_, z2_, z3_); KAIRN_C4_OUT(z0_, z1_, z2_, z3_))
KAIRN_UPWARD4_COMPOSITION(compose_to2_from2_mul, "llllllllllllllll", "llllllll", 'u',
                          "upward_to_upward2_4 upward_from_upward2_4 upward_mul_4", 0, 0,
    KAIRN_C4_ABCD KAIRN_C4_Z P h_; P l_; upward_to_upward2_4(KAIRN_C4_X, h_, l_); upward_from_upward2_4(h_, l_, a_, b_, c_, d_);
    upward_mul_4(a_, b_, c_, d_, KAIRN_C4_Y, z0_, z1_, z2_, z3_); KAIRN_C4_OUT(z0_, z1_, z2_, z3_))

// --- The conversion to the default type: upward_to_upward2_4 (exact) into upward_to_interval_2 (to
// nearest, outside a scope), after the negation too.
KAIRN_UPWARD4_COMPOSITION(compose_to2_to_interval, "llllllll", "llll", 'n', "upward_to_upward2_4 upward_to_interval_2", 0, 0,
    P h_; P l_; T l0_; T l1_; T h0_; T h1_; upward_to_upward2_4(KAIRN_C4_X, h_, l_);
    upward_to_interval_2(h_, l_, l0_, l1_, h0_, h1_); out[0] = l0_; out[1] = l1_; out[2] = h0_; out[3] = h1_;)
KAIRN_UPWARD4_COMPOSITION(compose_neg_to2_to_interval, "llllllll", "llll", 'n',
                          "upward_neg_4 upward_to_upward2_4 upward_to_interval_2", 0, 0,
    KAIRN_C4_ABCD P h_; P l_; T l0_; T l1_; T h0_; T h1_; upward_neg_4(KAIRN_C4_X, a_, b_, c_, d_);
    upward_to_upward2_4(a_, b_, c_, d_, h_, l_); upward_to_interval_2(h_, l_, l0_, l1_, h0_, h1_);
    out[0] = l0_; out[1] = l1_; out[2] = h0_; out[3] = h1_;)

// --- upward_make_4 (no barrier on its outputs) into each kernel that rounds and reads a state.
KAIRN_UPWARD4_COMPOSITION(compose_make_add, "llllllllll", "llllllll", 'u', "upward_make_4 upward_add_4", 0, 0,
    KAIRN_C4_ABCD KAIRN_C4_Z upward_make_4(in[0], in[1], a_, b_, c_, d_);
    upward_add_4(a_, b_, c_, d_, KAIRN_C4_AT(2), z0_, z1_, z2_, z3_); KAIRN_C4_OUT(z0_, z1_, z2_, z3_))
KAIRN_UPWARD4_COMPOSITION(compose_make_sub, "llllllllll", "llllllll", 'u', "upward_make_4 upward_sub_4", 0, 0,
    KAIRN_C4_ABCD KAIRN_C4_Z upward_make_4(in[0], in[1], a_, b_, c_, d_);
    upward_sub_4(KAIRN_C4_AT(2), a_, b_, c_, d_, z0_, z1_, z2_, z3_); KAIRN_C4_OUT(z0_, z1_, z2_, z3_))
KAIRN_UPWARD4_COMPOSITION(compose_make_mul, "llllllllll", "llllllll", 'u', "upward_make_4 upward_mul_4", 0, 0,
    KAIRN_C4_ABCD KAIRN_C4_Z upward_make_4(in[0], in[1], a_, b_, c_, d_);
    upward_mul_4(a_, b_, c_, d_, KAIRN_C4_AT(2), z0_, z1_, z2_, z3_); KAIRN_C4_OUT(z0_, z1_, z2_, z3_))
KAIRN_UPWARD4_COMPOSITION(compose_make_mul_special, "llllllllll", "llllllll", 'u', "upward_make_4 upward_mul_special_4", 0, 0,
    KAIRN_C4_ABCD KAIRN_C4_Z upward_make_4(in[0], in[1], a_, b_, c_, d_);
    upward_mul_special_4(a_, b_, c_, d_, KAIRN_C4_AT(2), z0_, z1_, z2_, z3_); KAIRN_C4_OUT(z0_, z1_, z2_, z3_))
KAIRN_UPWARD4_COMPOSITION(compose_make_sqr, "ll", "llllllll", 'u', "upward_make_4 upward_sqr_4", 0, 0,
    KAIRN_C4_ABCD KAIRN_C4_Z upward_make_4(in[0], in[1], a_, b_, c_, d_);
    upward_sqr_4(a_, b_, c_, d_, z0_, z1_, z2_, z3_); KAIRN_C4_OUT(z0_, z1_, z2_, z3_))
KAIRN_UPWARD4_COMPOSITION(compose_make_add_num, "lll", "llllllll", 'u', "upward_make_4 upward_add_num_4", 0, 0,
    KAIRN_C4_ABCD KAIRN_C4_Z upward_make_4(in[0], in[1], a_, b_, c_, d_);
    upward_add_num_4(a_, b_, c_, d_, in[2], z0_, z1_, z2_, z3_); KAIRN_C4_OUT(z0_, z1_, z2_, z3_))
KAIRN_UPWARD4_COMPOSITION(compose_make_mul_num, "lll", "llllllll", 'u', "upward_make_4 upward_mul_num_4", 0, 0,
    KAIRN_C4_ABCD KAIRN_C4_Z upward_make_4(in[0], in[1], a_, b_, c_, d_);
    upward_mul_num_4(a_, b_, c_, d_, in[2], z0_, z1_, z2_, z3_); KAIRN_C4_OUT(z0_, z1_, z2_, z3_))
KAIRN_UPWARD4_COMPOSITION(compose_make_width, "ll", "l", 'u', "upward_make_4 upward_width_4", 0, 0,
    KAIRN_C4_ABCD T w_; upward_make_4(in[0], in[1], a_, b_, c_, d_); upward_width_4(a_, b_, c_, d_, w_); out[0] = w_;)
KAIRN_UPWARD4_COMPOSITION(compose_make_radius, "ll", "l", 'u', "upward_make_4 upward_radius_4", 0, 0,
    KAIRN_C4_ABCD T r_; upward_make_4(in[0], in[1], a_, b_, c_, d_); upward_radius_4(a_, b_, c_, d_, r_); out[0] = r_;)

// --- The program's own arithmetic into the kernels: a product (rounded in the composition's mode) and
// the negation of one as the bounds given to upward_make_4, as a one-limb state given to
// upward_from_upward1_4, as a two-limb state given to upward_from_upward2_4, as the number of the
// operations with a number; a negation of the program as that number; and a product through
// upward_make_4 and upward_neg_4 into a product.
KAIRN_UPWARD4_COMPOSITION(compose_prod_make_add, "llllllllllll", "llllllll", 'u', "upward_make_4 upward_add_4", 2, 0,
    KAIRN_C4_ABCD KAIRN_C4_Z upward_make_4(in[0] * in[1], in[2] * in[3], a_, b_, c_, d_);
    upward_add_4(a_, b_, c_, d_, KAIRN_C4_AT(4), z0_, z1_, z2_, z3_); KAIRN_C4_OUT(z0_, z1_, z2_, z3_))
KAIRN_UPWARD4_COMPOSITION(compose_prod_make_mul, "llllllllllll", "llllllll", 'u', "upward_make_4 upward_mul_4", 2, 0,
    KAIRN_C4_ABCD KAIRN_C4_Z upward_make_4(in[0] * in[1], in[2] * in[3], a_, b_, c_, d_);
    upward_mul_4(a_, b_, c_, d_, KAIRN_C4_AT(4), z0_, z1_, z2_, z3_); KAIRN_C4_OUT(z0_, z1_, z2_, z3_))
KAIRN_UPWARD4_COMPOSITION(compose_prod_make_sqr, "llll", "llllllll", 'u', "upward_make_4 upward_sqr_4", 2, 0,
    KAIRN_C4_ABCD KAIRN_C4_Z upward_make_4(in[0] * in[1], in[2] * in[3], a_, b_, c_, d_);
    upward_sqr_4(a_, b_, c_, d_, z0_, z1_, z2_, z3_); KAIRN_C4_OUT(z0_, z1_, z2_, z3_))
KAIRN_UPWARD4_COMPOSITION(compose_negprod_make_mul, "llllllllllll", "llllllll", 'u', "upward_make_4 upward_mul_4", 2, 1,
    KAIRN_C4_ABCD KAIRN_C4_Z upward_make_4(-(in[0] * in[1]), in[2] * in[3], a_, b_, c_, d_);
    upward_mul_4(a_, b_, c_, d_, KAIRN_C4_AT(4), z0_, z1_, z2_, z3_); KAIRN_C4_OUT(z0_, z1_, z2_, z3_))
KAIRN_UPWARD4_COMPOSITION(compose_prod_make_neg_mul, "llllllllllll", "llllllll", 'u', "upward_make_4 upward_neg_4 upward_mul_4", 2, 0,
    KAIRN_C4_ABCD KAIRN_C4_Z P e_; P f_; P g_; P h_; upward_make_4(in[0] * in[1], in[2] * in[3], a_, b_, c_, d_);
    upward_neg_4(a_, b_, c_, d_, e_, f_, g_, h_);
    upward_mul_4(e_, f_, g_, h_, KAIRN_C4_AT(4), z0_, z1_, z2_, z3_); KAIRN_C4_OUT(z0_, z1_, z2_, z3_))
KAIRN_UPWARD4_COMPOSITION(compose_prod_from1_add, "llllllllllll", "llllllll", 'u', "upward_from_upward1_4 upward_add_4", 2, 0,
    KAIRN_C4_ABCD KAIRN_C4_Z upward_from_upward1_4(pair_make(in[0] * in[1], in[2] * in[3]), a_, b_, c_, d_);
    upward_add_4(a_, b_, c_, d_, KAIRN_C4_AT(4), z0_, z1_, z2_, z3_); KAIRN_C4_OUT(z0_, z1_, z2_, z3_))
KAIRN_UPWARD4_COMPOSITION(compose_prod_from1_mul, "llllllllllll", "llllllll", 'u', "upward_from_upward1_4 upward_mul_4", 2, 0,
    KAIRN_C4_ABCD KAIRN_C4_Z upward_from_upward1_4(pair_make(in[0] * in[1], in[2] * in[3]), a_, b_, c_, d_);
    upward_mul_4(a_, b_, c_, d_, KAIRN_C4_AT(4), z0_, z1_, z2_, z3_); KAIRN_C4_OUT(z0_, z1_, z2_, z3_))
KAIRN_UPWARD4_COMPOSITION(compose_prod_from2_mul, "llllllllllll", "llllllll", 'u', "upward_from_upward2_4 upward_mul_4", 2, 0,
    KAIRN_C4_ABCD KAIRN_C4_Z
    upward_from_upward2_4(pair_make(in[0] * in[1], in[2] * in[3]), pair_make(T(0), T(0)), a_, b_, c_, d_);
    upward_mul_4(a_, b_, c_, d_, KAIRN_C4_AT(4), z0_, z1_, z2_, z3_); KAIRN_C4_OUT(z0_, z1_, z2_, z3_))
KAIRN_UPWARD4_COMPOSITION(compose_prod_add_num, "llllllllll", "llllllll", 'u', "upward_add_num_4", 1, 0,
    KAIRN_C4_Z upward_add_num_4(KAIRN_C4_X, in[8] * in[9], z0_, z1_, z2_, z3_); KAIRN_C4_OUT(z0_, z1_, z2_, z3_))
KAIRN_UPWARD4_COMPOSITION(compose_negprod_mul_num, "llllllllll", "llllllll", 'u', "upward_mul_num_4", 1, 1,
    KAIRN_C4_Z upward_mul_num_4(KAIRN_C4_X, -(in[8] * in[9]), z0_, z1_, z2_, z3_); KAIRN_C4_OUT(z0_, z1_, z2_, z3_))
KAIRN_UPWARD4_COMPOSITION(compose_negnum_mul_num, "lllllllll", "llllllll", 'u', "upward_mul_num_4", 0, 0,
    KAIRN_C4_Z upward_mul_num_4(KAIRN_C4_X, -in[8], z0_, z1_, z2_, z3_); KAIRN_C4_OUT(z0_, z1_, z2_, z3_))
// upward_make_4's negated lower bound (in the two-number form -lo, selected) in a product of the
// program's: the negation must not be taken into the product, which would round the other way.
KAIRN_UPWARD4_COMPOSITION(compose_make_prod, "lll", "l", 'u', "upward_make_4", 1, 0,
    KAIRN_C4_ABCD upward_make_4(in[0], in[1], a_, b_, c_, d_); out[0] = pair_nlower(a_) * in[2];)

// --- A kernel that rounds into an exact kernel and on: its output through the negation into another
// that rounds, into the predicates and the conversions to one and two limbs; upward_bounds_4 into
// upward_make_4.
KAIRN_UPWARD4_COMPOSITION(compose_add_neg_mul, "llllllllllllllll", "llllllll", 'u', "upward_add_4 upward_neg_4 upward_mul_4", 0, 0,
    KAIRN_C4_ABCD KAIRN_C4_Z P e_; P f_; P g_; P h_; upward_add_4(KAIRN_C4_X, KAIRN_C4_Y, a_, b_, c_, d_);
    upward_neg_4(a_, b_, c_, d_, e_, f_, g_, h_);
    upward_mul_4(e_, f_, g_, h_, KAIRN_C4_X, z0_, z1_, z2_, z3_); KAIRN_C4_OUT(z0_, z1_, z2_, z3_))
KAIRN_UPWARD4_COMPOSITION(compose_mul_neg_add, "llllllllllllllll", "llllllll", 'u', "upward_mul_4 upward_neg_4 upward_add_4", 0, 0,
    KAIRN_C4_ABCD KAIRN_C4_Z P e_; P f_; P g_; P h_; upward_mul_4(KAIRN_C4_X, KAIRN_C4_Y, a_, b_, c_, d_);
    upward_neg_4(a_, b_, c_, d_, e_, f_, g_, h_);
    upward_add_4(e_, f_, g_, h_, KAIRN_C4_Y, z0_, z1_, z2_, z3_); KAIRN_C4_OUT(z0_, z1_, z2_, z3_))
KAIRN_UPWARD4_COMPOSITION(compose_add_positive, "llllllllllllllll", "m", 'u', "upward_add_4 upward_positive_4", 0, 0,
    KAIRN_C4_ABCD bool m_; upward_add_4(KAIRN_C4_X, KAIRN_C4_Y, a_, b_, c_, d_); upward_positive_4(a_, b_, c_, d_, m_);
    mo[0] = m_;)
KAIRN_UPWARD4_COMPOSITION(compose_sub_negative, "llllllllllllllll", "m", 'u', "upward_sub_4 upward_negative_4", 0, 0,
    KAIRN_C4_ABCD bool m_; upward_sub_4(KAIRN_C4_X, KAIRN_C4_Y, a_, b_, c_, d_); upward_negative_4(a_, b_, c_, d_, m_);
    mo[0] = m_;)
KAIRN_UPWARD4_COMPOSITION(compose_mul_zero, "llllllllllllllll", "m", 'u', "upward_mul_4 upward_zero_4", 0, 0,
    KAIRN_C4_ABCD bool m_; upward_mul_4(KAIRN_C4_X, KAIRN_C4_Y, a_, b_, c_, d_); upward_zero_4(a_, b_, c_, d_, m_);
    mo[0] = m_;)
KAIRN_UPWARD4_COMPOSITION(compose_sqr_empty, "llllllll", "m", 'u', "upward_sqr_4 upward_empty_4", 0, 0,
    KAIRN_C4_ABCD bool m_; upward_sqr_4(KAIRN_C4_X, a_, b_, c_, d_); upward_empty_4(a_, b_, c_, d_, m_); mo[0] = m_;)
KAIRN_UPWARD4_COMPOSITION(compose_mul_to1, "llllllllllllllll", "ll", 'u', "upward_mul_4 upward_to_upward1_4", 0, 0,
    KAIRN_C4_ABCD P o_; upward_mul_4(KAIRN_C4_X, KAIRN_C4_Y, a_, b_, c_, d_); upward_to_upward1_4(a_, b_, c_, d_, o_);
    out[0] = pair_upper(o_); out[1] = pair_nlower(o_);)
KAIRN_UPWARD4_COMPOSITION(compose_add_to2, "llllllllllllllll", "llll", 'u', "upward_add_4 upward_to_upward2_4", 0, 0,
    KAIRN_C4_ABCD P h_; P l_; upward_add_4(KAIRN_C4_X, KAIRN_C4_Y, a_, b_, c_, d_); upward_to_upward2_4(a_, b_, c_, d_, h_, l_);
    out[0] = pair_upper(h_); out[1] = pair_nlower(h_); out[2] = pair_upper(l_); out[3] = pair_nlower(l_);)
KAIRN_UPWARD4_COMPOSITION(compose_bounds_make_mul, "llllllllllllllll", "llllllll", 'u',
                          "upward_bounds_4 upward_make_4 upward_mul_4", 0, 0,
    KAIRN_C4_ABCD KAIRN_C4_Z T lo_; T hi_; upward_bounds_4(KAIRN_C4_X, lo_, hi_);
    upward_make_4(lo_, hi_, a_, b_, c_, d_);
    upward_mul_4(a_, b_, c_, d_, KAIRN_C4_Y, z0_, z1_, z2_, z3_); KAIRN_C4_OUT(z0_, z1_, z2_, z3_))
// Stage S1: the two exact kernels of stage S1 that have no barrier (they compare and
// select only, no sign change), each on a result that rounds.
KAIRN_UPWARD4_COMPOSITION(compose_add_abs, "llllllllllllllll", "llllllll", 'u', "upward_add_4 upward_abs_4", 0, 0,
    KAIRN_C4_ABCD KAIRN_C4_Z upward_add_4(KAIRN_C4_X, KAIRN_C4_Y, a_, b_, c_, d_);
    upward_abs_4(a_, b_, c_, d_, z0_, z1_, z2_, z3_); KAIRN_C4_OUT(z0_, z1_, z2_, z3_))
KAIRN_UPWARD4_COMPOSITION(compose_mul_common, "llllllllllllllll", "m", 'u', "upward_mul_4 upward_common_4", 0, 0,
    KAIRN_C4_ABCD bool m_; upward_mul_4(KAIRN_C4_X, KAIRN_C4_Y, a_, b_, c_, d_); upward_common_4(a_, b_, c_, d_, m_);
    mo[0] = m_;)
