// Compositions of the kernels of the round-up interval of two limbs (include/kairn/gen/upward2.hpp,
// UNVERIFIED), written by hand: the tests of the barriers that the printers leave out
// (docs/developer/design/upward-multi.md, "The rules", U4' and U8). A kernel that moves, compares and
// selects only (upward_neg_2, upward_from_upward1_2, upward_to_upward1_2, the predicates) has no
// barrier, and upward_make_2 none on its outputs; each composition below gives such an output, or a
// value the program computed (a product, the negation of a product), to the kernels after it, all
// forced inline into one function, so that a compiler sees across them what it would see in a
// program.
//
//   KAIRN_UPWARD2_COMPOSITION(NAME, IN, OUT, ROUNDING, KERNELS, PRODUCTS, NEGATED, BODY...)
//
// NAME, IN, OUT and ROUNDING as in gen/tests/upward2_kernels.inc (in[i], out[i]: the limbs by position
// among the inputs and outputs, a state its four limbs as stored, uh nh ul nl; mo[i] the masks; P the
// pair type and T the limb type, double or float: the runner and the unit have a table of each);
// KERNELS the kernels the body calls, in order; PRODUCTS the number of multiplications the body
// computes itself (the program's own products, in the mode of the composition), NEGATED
// how many of them it negates, -(a * b): a compiler may make each one negated multiplication (FNMUL
// on arm64, which negates the rounded product: the program's expression exactly; what rule U3
// excludes is a negation folded into a kernel's product, which negates before rounding). The runner
// gen/tests/upward2_runner.cpp completes them as kernels, and gen/tests/test_upward2_cxx.py
// (COMPOSITIONS, the same compositions run kernel by kernel by the interpreter) compares its lines
// byte for byte; tests/objcode/upward2_unit.cpp makes each one a function, whose fused
// multiply-adds, multiplications and additions objcode.py --upward2 compares under -ffp-contract=off,
// on and fast. A composition rounding to nearest (ROUNDING 'n') runs outside a scope.

#ifndef KAIRN_UPWARD2_COMPOSITION_HELPERS
#define KAIRN_UPWARD2_COMPOSITION_HELPERS
// The state of in[0..3] and of in[4..7]: its heads and its second limbs, two pair arguments.
#define KAIRN_C2_X pair_make(in[0], in[1]), pair_make(in[2], in[3])
#define KAIRN_C2_Y pair_make(in[4], in[5]), pair_make(in[6], in[7])
// A state's four limbs to out[0..3], as stored.
#define KAIRN_C2_OUT(H, L)       \
    out[0] = pair_upper(H);      \
    out[1] = pair_nlower(H);     \
    out[2] = pair_upper(L);      \
    out[3] = pair_nlower(L);
#endif

// --- An exact kernel's output into each kernel that rounds: the negation (two exchanges of lanes).
KAIRN_UPWARD2_COMPOSITION(compose_neg_add, "llllllll", "llll", 'u', "upward_neg_2 upward_add_2", 0, 0,
    P a_; P b_; P zh_; P zl_; upward_neg_2(KAIRN_C2_X, a_, b_); upward_add_2(a_, b_, KAIRN_C2_Y, zh_, zl_);
    KAIRN_C2_OUT(zh_, zl_))
KAIRN_UPWARD2_COMPOSITION(compose_neg_sub, "llllllll", "llll", 'u', "upward_neg_2 upward_sub_2", 0, 0,
    P a_; P b_; P zh_; P zl_; upward_neg_2(KAIRN_C2_X, a_, b_); upward_sub_2(KAIRN_C2_Y, a_, b_, zh_, zl_);
    KAIRN_C2_OUT(zh_, zl_))
KAIRN_UPWARD2_COMPOSITION(compose_neg_mul, "llllllll", "llll", 'u', "upward_neg_2 upward_mul_2", 0, 0,
    P a_; P b_; P zh_; P zl_; upward_neg_2(KAIRN_C2_X, a_, b_); upward_mul_2(a_, b_, KAIRN_C2_Y, zh_, zl_);
    KAIRN_C2_OUT(zh_, zl_))
KAIRN_UPWARD2_COMPOSITION(compose_neg_mul_sel2, "llllllll", "llll", 'u', "upward_neg_2 upward_mul_sel2_2", 0, 0,
    P a_; P b_; P zh_; P zl_; upward_neg_2(KAIRN_C2_Y, a_, b_); upward_mul_sel2_2(KAIRN_C2_X, a_, b_, zh_, zl_);
    KAIRN_C2_OUT(zh_, zl_))
KAIRN_UPWARD2_COMPOSITION(compose_neg_mul_special, "llllllll", "llll", 'u', "upward_neg_2 upward_mul_special_2", 0, 0,
    P a_; P b_; P zh_; P zl_; upward_neg_2(KAIRN_C2_X, a_, b_); upward_mul_special_2(a_, b_, KAIRN_C2_Y, zh_, zl_);
    KAIRN_C2_OUT(zh_, zl_))
KAIRN_UPWARD2_COMPOSITION(compose_neg_sqr, "llll", "llll", 'u', "upward_neg_2 upward_sqr_2", 0, 0,
    P a_; P b_; P zh_; P zl_; upward_neg_2(KAIRN_C2_X, a_, b_); upward_sqr_2(a_, b_, zh_, zl_); KAIRN_C2_OUT(zh_, zl_))
KAIRN_UPWARD2_COMPOSITION(compose_neg_add_num, "lllll", "llll", 'u', "upward_neg_2 upward_add_num_2", 0, 0,
    P a_; P b_; P zh_; P zl_; upward_neg_2(KAIRN_C2_X, a_, b_); upward_add_num_2(a_, b_, in[4], zh_, zl_);
    KAIRN_C2_OUT(zh_, zl_))
KAIRN_UPWARD2_COMPOSITION(compose_neg_mul_num, "lllll", "llll", 'u', "upward_neg_2 upward_mul_num_2", 0, 0,
    P a_; P b_; P zh_; P zl_; upward_neg_2(KAIRN_C2_X, a_, b_); upward_mul_num_2(a_, b_, in[4], zh_, zl_);
    KAIRN_C2_OUT(zh_, zl_))
KAIRN_UPWARD2_COMPOSITION(compose_neg_width, "llll", "l", 'u', "upward_neg_2 upward_width_2", 0, 0,
    P a_; P b_; T w_; upward_neg_2(KAIRN_C2_X, a_, b_); upward_width_2(a_, b_, w_); out[0] = w_;)
KAIRN_UPWARD2_COMPOSITION(compose_neg_radius, "llll", "l", 'u', "upward_neg_2 upward_radius_2", 0, 0,
    P a_; P b_; T r_; upward_neg_2(KAIRN_C2_X, a_, b_); upward_radius_2(a_, b_, r_); out[0] = r_;)
KAIRN_UPWARD2_COMPOSITION(compose_neg_to_interval, "llll", "llll", 'n', "upward_neg_2 upward_to_interval_2", 0, 0,
    P a_; P b_; T l0_; T l1_; T h0_; T h1_; upward_neg_2(KAIRN_C2_X, a_, b_);
    upward_to_interval_2(a_, b_, l0_, l1_, h0_, h1_); out[0] = l0_; out[1] = l1_; out[2] = h0_; out[3] = h1_;)

// --- The conversions from and to one limb (moves and selects), into the kernels that round.
KAIRN_UPWARD2_COMPOSITION(compose_from1_add, "llllll", "llll", 'u', "upward_from_upward1_2 upward_add_2", 0, 0,
    P a_; P b_; P zh_; P zl_; upward_from_upward1_2(pair_make(in[0], in[1]), a_, b_);
    upward_add_2(a_, b_, pair_make(in[2], in[3]), pair_make(in[4], in[5]), zh_, zl_); KAIRN_C2_OUT(zh_, zl_))
KAIRN_UPWARD2_COMPOSITION(compose_from1_mul, "llllll", "llll", 'u', "upward_from_upward1_2 upward_mul_2", 0, 0,
    P a_; P b_; P zh_; P zl_; upward_from_upward1_2(pair_make(in[4], in[5]), a_, b_);
    upward_mul_2(pair_make(in[0], in[1]), pair_make(in[2], in[3]), a_, b_, zh_, zl_); KAIRN_C2_OUT(zh_, zl_))
KAIRN_UPWARD2_COMPOSITION(compose_from1_sqr, "ll", "llll", 'u', "upward_from_upward1_2 upward_sqr_2", 0, 0,
    P a_; P b_; P zh_; P zl_; upward_from_upward1_2(pair_make(in[0], in[1]), a_, b_); upward_sqr_2(a_, b_, zh_, zl_);
    KAIRN_C2_OUT(zh_, zl_))
KAIRN_UPWARD2_COMPOSITION(compose_from1_mul_num, "lll", "llll", 'u', "upward_from_upward1_2 upward_mul_num_2", 0, 0,
    P a_; P b_; P zh_; P zl_; upward_from_upward1_2(pair_make(in[0], in[1]), a_, b_);
    upward_mul_num_2(a_, b_, in[2], zh_, zl_); KAIRN_C2_OUT(zh_, zl_))
KAIRN_UPWARD2_COMPOSITION(compose_to1_from1_mul, "llllllll", "llll", 'u',
    "upward_to_upward1_2 upward_from_upward1_2 upward_mul_2", 0, 0,
    P o_; P a_; P b_; P zh_; P zl_; upward_to_upward1_2(KAIRN_C2_X, o_); upward_from_upward1_2(o_, a_, b_);
    upward_mul_2(a_, b_, KAIRN_C2_Y, zh_, zl_); KAIRN_C2_OUT(zh_, zl_))

// --- upward_make_2 (its negation of the lower bound printed 0 - lo, no barrier on its outputs) into
// each kernel that rounds.
KAIRN_UPWARD2_COMPOSITION(compose_make_add, "llllll", "llll", 'u', "upward_make_2 upward_add_2", 0, 0,
    P a_; P b_; P zh_; P zl_; upward_make_2(in[0], in[1], a_, b_);
    upward_add_2(a_, b_, pair_make(in[2], in[3]), pair_make(in[4], in[5]), zh_, zl_); KAIRN_C2_OUT(zh_, zl_))
KAIRN_UPWARD2_COMPOSITION(compose_make_sub, "llllll", "llll", 'u', "upward_make_2 upward_sub_2", 0, 0,
    P a_; P b_; P zh_; P zl_; upward_make_2(in[0], in[1], a_, b_);
    upward_sub_2(pair_make(in[2], in[3]), pair_make(in[4], in[5]), a_, b_, zh_, zl_); KAIRN_C2_OUT(zh_, zl_))
KAIRN_UPWARD2_COMPOSITION(compose_make_mul, "llllll", "llll", 'u', "upward_make_2 upward_mul_2", 0, 0,
    P a_; P b_; P zh_; P zl_; upward_make_2(in[0], in[1], a_, b_);
    upward_mul_2(a_, b_, pair_make(in[2], in[3]), pair_make(in[4], in[5]), zh_, zl_); KAIRN_C2_OUT(zh_, zl_))
KAIRN_UPWARD2_COMPOSITION(compose_make_mul_sel2, "llllll", "llll", 'u', "upward_make_2 upward_mul_sel2_2", 0, 0,
    P a_; P b_; P zh_; P zl_; upward_make_2(in[0], in[1], a_, b_);
    upward_mul_sel2_2(pair_make(in[2], in[3]), pair_make(in[4], in[5]), a_, b_, zh_, zl_); KAIRN_C2_OUT(zh_, zl_))
KAIRN_UPWARD2_COMPOSITION(compose_make_mul_special, "llllll", "llll", 'u', "upward_make_2 upward_mul_special_2", 0, 0,
    P a_; P b_; P zh_; P zl_; upward_make_2(in[0], in[1], a_, b_);
    upward_mul_special_2(a_, b_, pair_make(in[2], in[3]), pair_make(in[4], in[5]), zh_, zl_); KAIRN_C2_OUT(zh_, zl_))
KAIRN_UPWARD2_COMPOSITION(compose_make_sqr, "ll", "llll", 'u', "upward_make_2 upward_sqr_2", 0, 0,
    P a_; P b_; P zh_; P zl_; upward_make_2(in[0], in[1], a_, b_); upward_sqr_2(a_, b_, zh_, zl_); KAIRN_C2_OUT(zh_, zl_))
KAIRN_UPWARD2_COMPOSITION(compose_make_add_num, "lll", "llll", 'u', "upward_make_2 upward_add_num_2", 0, 0,
    P a_; P b_; P zh_; P zl_; upward_make_2(in[0], in[1], a_, b_); upward_add_num_2(a_, b_, in[2], zh_, zl_);
    KAIRN_C2_OUT(zh_, zl_))
KAIRN_UPWARD2_COMPOSITION(compose_make_mul_num, "lll", "llll", 'u', "upward_make_2 upward_mul_num_2", 0, 0,
    P a_; P b_; P zh_; P zl_; upward_make_2(in[0], in[1], a_, b_); upward_mul_num_2(a_, b_, in[2], zh_, zl_);
    KAIRN_C2_OUT(zh_, zl_))
KAIRN_UPWARD2_COMPOSITION(compose_make_width, "ll", "l", 'u', "upward_make_2 upward_width_2", 0, 0,
    P a_; P b_; T w_; upward_make_2(in[0], in[1], a_, b_); upward_width_2(a_, b_, w_); out[0] = w_;)
KAIRN_UPWARD2_COMPOSITION(compose_make_radius, "ll", "l", 'u', "upward_make_2 upward_radius_2", 0, 0,
    P a_; P b_; T r_; upward_make_2(in[0], in[1], a_, b_); upward_radius_2(a_, b_, r_); out[0] = r_;)

// --- The program's own arithmetic into the kernels: a product (rounded in the composition's mode) and
// the negation of one as the bounds given to upward_make_2, as a one-limb state given to
// upward_from_upward1_2, as the number of the operations with a number; a negation of the program
// as that number; and a product through upward_make_2 and upward_neg_2 into a product.
KAIRN_UPWARD2_COMPOSITION(compose_prod_make_add, "llllllll", "llll", 'u', "upward_make_2 upward_add_2", 2, 0,
    P a_; P b_; P zh_; P zl_; upward_make_2(in[0] * in[1], in[2] * in[3], a_, b_); upward_add_2(a_, b_, KAIRN_C2_Y, zh_, zl_);
    KAIRN_C2_OUT(zh_, zl_))
KAIRN_UPWARD2_COMPOSITION(compose_prod_make_mul, "llllllll", "llll", 'u', "upward_make_2 upward_mul_2", 2, 0,
    P a_; P b_; P zh_; P zl_; upward_make_2(in[0] * in[1], in[2] * in[3], a_, b_); upward_mul_2(a_, b_, KAIRN_C2_Y, zh_, zl_);
    KAIRN_C2_OUT(zh_, zl_))
KAIRN_UPWARD2_COMPOSITION(compose_prod_make_sqr, "llll", "llll", 'u', "upward_make_2 upward_sqr_2", 2, 0,
    P a_; P b_; P zh_; P zl_; upward_make_2(in[0] * in[1], in[2] * in[3], a_, b_); upward_sqr_2(a_, b_, zh_, zl_);
    KAIRN_C2_OUT(zh_, zl_))
KAIRN_UPWARD2_COMPOSITION(compose_negprod_make_mul, "llllllll", "llll", 'u', "upward_make_2 upward_mul_2", 2, 1,
    P a_; P b_; P zh_; P zl_; upward_make_2(-(in[0] * in[1]), in[2] * in[3], a_, b_); upward_mul_2(a_, b_, KAIRN_C2_Y, zh_, zl_);
    KAIRN_C2_OUT(zh_, zl_))
KAIRN_UPWARD2_COMPOSITION(compose_prod_make_neg_mul, "llllllll", "llll", 'u', "upward_make_2 upward_neg_2 upward_mul_2", 2, 0,
    P a_; P b_; P c_; P d_; P zh_; P zl_; upward_make_2(in[0] * in[1], in[2] * in[3], a_, b_); upward_neg_2(a_, b_, c_, d_);
    upward_mul_2(c_, d_, KAIRN_C2_Y, zh_, zl_); KAIRN_C2_OUT(zh_, zl_))
KAIRN_UPWARD2_COMPOSITION(compose_prod_from1_add, "llllllll", "llll", 'u', "upward_from_upward1_2 upward_add_2", 2, 0,
    P a_; P b_; P zh_; P zl_; upward_from_upward1_2(pair_make(in[0] * in[1], in[2] * in[3]), a_, b_);
    upward_add_2(a_, b_, KAIRN_C2_Y, zh_, zl_); KAIRN_C2_OUT(zh_, zl_))
KAIRN_UPWARD2_COMPOSITION(compose_prod_from1_mul, "llllllll", "llll", 'u', "upward_from_upward1_2 upward_mul_2", 2, 0,
    P a_; P b_; P zh_; P zl_; upward_from_upward1_2(pair_make(in[0] * in[1], in[2] * in[3]), a_, b_);
    upward_mul_2(a_, b_, KAIRN_C2_Y, zh_, zl_); KAIRN_C2_OUT(zh_, zl_))
KAIRN_UPWARD2_COMPOSITION(compose_prod_add_num, "llllll", "llll", 'u', "upward_add_num_2", 1, 0,
    P zh_; P zl_; upward_add_num_2(KAIRN_C2_X, in[4] * in[5], zh_, zl_); KAIRN_C2_OUT(zh_, zl_))
KAIRN_UPWARD2_COMPOSITION(compose_negprod_mul_num, "llllll", "llll", 'u', "upward_mul_num_2", 1, 1,
    P zh_; P zl_; upward_mul_num_2(KAIRN_C2_X, -(in[4] * in[5]), zh_, zl_); KAIRN_C2_OUT(zh_, zl_))
KAIRN_UPWARD2_COMPOSITION(compose_negnum_mul_num, "lllll", "llll", 'u', "upward_mul_num_2", 0, 0,
    P zh_; P zl_; upward_mul_num_2(KAIRN_C2_X, -in[4], zh_, zl_); KAIRN_C2_OUT(zh_, zl_))
// upward_make_2's negated lower bound (in the two-number form -lo, selected) in a product of the
// program's: the negation must not be taken into the product, which would round the other way.
KAIRN_UPWARD2_COMPOSITION(compose_make_prod, "lll", "l", 'u', "upward_make_2", 1, 0,
    P a_; P b_; upward_make_2(in[0], in[1], a_, b_); out[0] = pair_nlower(a_) * in[2];)

// --- A kernel that rounds into an exact kernel and on: its output through the negation into another
// that rounds, into the predicates and the conversion to one limb; upward_bounds_2 into upward_make_2.
KAIRN_UPWARD2_COMPOSITION(compose_add_neg_mul, "llllllll", "llll", 'u', "upward_add_2 upward_neg_2 upward_mul_2", 0, 0,
    P a_; P b_; P c_; P d_; P zh_; P zl_; upward_add_2(KAIRN_C2_X, KAIRN_C2_Y, a_, b_); upward_neg_2(a_, b_, c_, d_);
    upward_mul_2(c_, d_, KAIRN_C2_X, zh_, zl_); KAIRN_C2_OUT(zh_, zl_))
KAIRN_UPWARD2_COMPOSITION(compose_mul_neg_add, "llllllll", "llll", 'u', "upward_mul_2 upward_neg_2 upward_add_2", 0, 0,
    P a_; P b_; P c_; P d_; P zh_; P zl_; upward_mul_2(KAIRN_C2_X, KAIRN_C2_Y, a_, b_); upward_neg_2(a_, b_, c_, d_);
    upward_add_2(c_, d_, KAIRN_C2_Y, zh_, zl_); KAIRN_C2_OUT(zh_, zl_))
KAIRN_UPWARD2_COMPOSITION(compose_add_positive, "llllllll", "m", 'u', "upward_add_2 upward_positive_2", 0, 0,
    P a_; P b_; bool m_; upward_add_2(KAIRN_C2_X, KAIRN_C2_Y, a_, b_); upward_positive_2(a_, b_, m_); mo[0] = m_;)
KAIRN_UPWARD2_COMPOSITION(compose_sub_negative, "llllllll", "m", 'u', "upward_sub_2 upward_negative_2", 0, 0,
    P a_; P b_; bool m_; upward_sub_2(KAIRN_C2_X, KAIRN_C2_Y, a_, b_); upward_negative_2(a_, b_, m_); mo[0] = m_;)
KAIRN_UPWARD2_COMPOSITION(compose_mul_zero, "llllllll", "m", 'u', "upward_mul_2 upward_zero_2", 0, 0,
    P a_; P b_; bool m_; upward_mul_2(KAIRN_C2_X, KAIRN_C2_Y, a_, b_); upward_zero_2(a_, b_, m_); mo[0] = m_;)
KAIRN_UPWARD2_COMPOSITION(compose_sqr_empty, "llll", "m", 'u', "upward_sqr_2 upward_empty_2", 0, 0,
    P a_; P b_; bool m_; upward_sqr_2(KAIRN_C2_X, a_, b_); upward_empty_2(a_, b_, m_); mo[0] = m_;)
KAIRN_UPWARD2_COMPOSITION(compose_mul_to1, "llllllll", "ll", 'u', "upward_mul_2 upward_to_upward1_2", 0, 0,
    P a_; P b_; P o_; upward_mul_2(KAIRN_C2_X, KAIRN_C2_Y, a_, b_); upward_to_upward1_2(a_, b_, o_);
    out[0] = pair_upper(o_); out[1] = pair_nlower(o_);)
KAIRN_UPWARD2_COMPOSITION(compose_bounds_make_mul, "llllllll", "llll", 'u', "upward_bounds_2 upward_make_2 upward_mul_2", 0, 0,
    T lo_; T hi_; P a_; P b_; P zh_; P zl_; upward_bounds_2(KAIRN_C2_X, lo_, hi_); upward_make_2(lo_, hi_, a_, b_);
    upward_mul_2(a_, b_, KAIRN_C2_Y, zh_, zl_); KAIRN_C2_OUT(zh_, zl_))
// Stage S1: the two exact kernels of stage S1 that have no barrier (they compare and
// select only, no sign change), each on a result that rounds.
KAIRN_UPWARD2_COMPOSITION(compose_add_abs, "llllllll", "llll", 'u', "upward_add_2 upward_abs_2", 0, 0,
    P a_; P b_; P zh_; P zl_; upward_add_2(KAIRN_C2_X, KAIRN_C2_Y, a_, b_); upward_abs_2(a_, b_, zh_, zl_);
    KAIRN_C2_OUT(zh_, zl_))
KAIRN_UPWARD2_COMPOSITION(compose_mul_common, "llllllll", "m", 'u', "upward_mul_2 upward_common_2", 0, 0,
    P a_; P b_; bool m_; upward_mul_2(KAIRN_C2_X, KAIRN_C2_Y, a_, b_); upward_common_2(a_, b_, m_); mo[0] = m_;)
