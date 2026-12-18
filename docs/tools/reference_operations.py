"""Which public operation of Kairn calls which kernel: the one table of the reference pages that
is written by hand. docs/tools/reference.py reads it; docs/tools/test_reference.py checks it
against gen/claims.json and against the comments of the public headers.

KERNELS has one entry per kernel of gen/claims.json, and each entry becomes one page,
docs/reference/KERNEL.md. An entry gives:

- group: where the page and its forms go in the index (GROUPS); a form can name another group;
- title: the page's name, in words;
- forms: the C++ expressions that reach the kernel. A form is the code as a client writes it,
  the type of each operand in order, and the type of the result. `T` is the limb type, float or
  double; `Expansion<T, 2>` is a number of two limbs, `Ball<T, 1>` a ball with a one-limb center.
  The header declaration of an operation whose comment names the kernel must be one of them
  (the test reads include/kairn/*.hpp); a form that reaches the kernel through an implicit
  conversion (a limb converted to a one-limb number, a point to a ball) has no declaration of
  its own, and says so in its note;
  A kernel with no forms is either a building block, part of other kernels, or an entry kernel
  (`entry: yes` in its description: today the finite cores of the Ball operations, and the
  steps of the folds over arrays that the program fills) that the public headers do not call
  yet; its page and the index say which. Give it forms only when a
  header calls it: the test fails on a form of a kernel that no header comment names. A function
  of `kairn::finite` is written `finite::add(x, y)`, a member function `X.name()`, with the object
  as its first operand;
- traits: the entries of kairn::traits whose constants come from this kernel's claims
  (traits<T> is also traits<float>, traits<double> and traits<Expansion<T, 1>>);
- note: optional, one sentence about the forms, shown under them.

EXACT lists the public operations that call no kernel: IEEE 754 operations on one limb,
construction and access, which only copy limbs, and the constants of include/kairn/rational.hpp,
which compute with integers. They appear in the index, not on pages of their own.

PAGES lists the pages of docs/reference/ written by hand for operations of EXACT that need more
than a line of the index, or for a header or a family of kernels as a whole: (group, title, file
name without .md). reference.py puts each in the nav after the kernel pages of its group, and
neither writes nor removes it.

Nothing here is a number, a bound or a status: those come from gen/claims.json and the stored
results, and the reference pages print them from there.
"""

E1 = "Expansion<T, 1>"
E2 = "Expansion<T, 2>"
# The experimental four-limb number (kairn/experimental/expansion4.hpp: EXPERIMENTAL, PARTLY VERIFIED).
E4 = "Expansion<T, 4>"
B1 = "Ball<T, 1>"
B2 = "Ball<T, 2>"
I1 = "Interval<T, 1>"
I2 = "Interval<T, 2>"
T = "T"
P1 = "Packed<T, 1>"
P2 = "Packed<T, 2>"
PK = "Packed<T, K>"
# The views of the functions on arrays (kairn/batch.hpp): read, and written; and their results.
V1 = "SoAView<const T, 1>"
V2 = "SoAView<const T, 2>"
W1 = "SoAView<T, 1>"
W2 = "SoAView<T, 2>"
R1 = "Reduction<Expansion<T, 1>>"
R2 = "Reduction<Expansion<T, 2>>"
SEQ = "Sequential"
A1 = "Accumulator<T, 1>"
A2 = "Accumulator<T, 2>"
# The accumulator (kairn/accumulator.hpp): what each operation does to its state.
ACC = "one more term; the bound of the whole history is `A.error_bound()` ([Accumulator](accumulator.md))"

# The groups of the index, in order: (id, title, what the group is).
GROUPS = [
    ("construction", "Construction and access",
     "Making numbers and balls, and reading their parts."),
    ("arithmetic", "Arithmetic", "Sums, differences, products, negation and absolute value. The operators "
     "of two limbs return IEEE-like results: canonical infinities and NaN, as `T` does."),
    ("finite", "Arithmetic without the fix-up",
     "`kairn::finite::`: the finite cores of the operators of two limbs, without the fix-up that makes "
     "infinities and NaN canonical; for one limb, the operators themselves."),
    ("comparisons", "Comparisons", "Whether one value is below, at most, or equal to another."),
    ("integers", "Roundings to an integer, minimum and maximum",
     "The exact operations of numbers: `floor`, `ceil`, `trunc`, `round` (ties away from zero) and `roundeven` (ties "
     "to even), whose result is an integer of the number's own type, and IEEE 754's minimum and maximum, a NaN when "
     "an operand is one. Each result is exact."),
    ("conversions", "Conversions to one limb", "A two-limb number rounded to a value of `T`."),
    ("scaling", "Scaling by a power of two", "`ldexp` and `half`, of numbers and of balls; for a ball exact when "
     "nothing underflows, unlike the scaling `X * a` by a `T`, whose radius grows even when `a` is a power of two."),
    ("ball", "Ball operations", "Arithmetic on balls: the result contains every result on points of the operands; "
     "and the interface a ball shares with an interval ([One enclosure interface](enclosure.md)): its bounds, the "
     "member and subset tests, the signs, the three-valued comparisons, the hull, the intersection, the split and "
     "the conversions. Of one limb the predicates are exact, and the comparisons exact when the sum of the radii "
     "is at most the largest finite number of `T`; of two they are certain but the signs, which are exact."),
    ("intervals", "Interval operations",
     "`Interval<T, k>` (`kairn/interval.hpp`): its constructors, the arithmetic of intervals of numbers of `T` and "
     "of two limbs, whose result contains every result on members of the operands, unbounded and empty intervals "
     "included, the hull, the intersection, the midpoint, the radius and the split, the conversions between an "
     "interval and a ball, and the predicates, the three-valued comparisons and the relations of IEEE 1788 "
     "([One enclosure interface](enclosure.md)), each exact. The arithmetic is not `constexpr` (its code is where "
     "`KAIRN_ENCLOSURE_CODE` puts it), nor the midpoint, the radius and the conversions of two limbs; the rest is, "
     "and of it only the midpoint, the radius, the split and the conversions round."),
    ("upward", "The round-up interval",
     "`kairn/upward.hpp`, an opt-in header that `kairn/kairn.hpp` does not include and that requires the options "
     "of [The round-up interval](../concepts/upward.md) (GCC and Clang `-frounding-math`, MSVC `/fp:strict`): one "
     "interval of `float` or `double` stored as its upper bound and its lower bound negated, the two lanes of one "
     "register, and computed under the rounding mode upward, which its scopes set. Its kernels are a family of "
     "their own, each stated in the IEEE model only, with the sums and products of its listing rounded upward; "
     "[its kernels](upward.md) says how to read their pages."),
    ("upward2", "The round-up interval of two limbs",
     "`kairn/upward2.hpp`, an opt-in header that includes `kairn/upward.hpp` and requires the same options (GCC "
     "and Clang `-frounding-math`; MSVC is refused), `double` only: `kairn::upward::Interval<double, 2>`, one "
     "interval whose bounds are each the exact sum of two `double`s, stored as its upper bound and its lower bound "
     "negated, and computed under the rounding mode upward, which the scopes of `kairn/upward.hpp` set "
     "([Two limbs](../concepts/upward.md#two-limbs)). Its kernels are a family of their own, with claims of their "
     "own (`gen/claims_upward2.json`), each stated in the IEEE model only; where one limb's bounds are exactly "
     "rounded, the statement bounds how far each bound of the result is from the exact one. "
     "[Two limbs](upward.md#two-limbs) says how to read their pages."),
    ("upward4", "The round-up interval of four limbs",
     "`kairn/upward4.hpp`, an opt-in header that includes `kairn/upward2.hpp` and requires the same options (GCC "
     "and Clang `-frounding-math`; MSVC is refused), `double` only: `kairn::upward::Interval<double, 4>`, one "
     "interval whose bounds are each the exact sum of four `double`s, stored as its upper bound and its lower bound "
     "negated, and computed under the rounding mode upward, which the scopes of `kairn/upward.hpp` set "
     "([Four limbs](../concepts/upward.md#four-limbs)). Its kernels are a family of their own, with claims of their "
     "own (`gen/claims_upward4.json`), each stated in the IEEE model only; the statements of the arithmetic claim "
     "soundness only: the result contains the exact range, and no statement says how far a bound of a sum, a "
     "product, a square, a width or a radius is from the exact one. [Four limbs](upward.md#four-limbs) says how to "
     "read their pages."),
    ("upwardk", "The round-up interval of any number of limbs",
     "`kairn/upward_k.hpp`, an opt-in header that includes `kairn/upward4.hpp` and requires the same options (GCC "
     "and Clang `-frounding-math`; MSVC is refused): `kairn::upward::Interval<T, K>` for `float` and `double` and "
     "every $K \\ge 2$ up to `KAIRN_UPWARD_MAX_LIMBS` (8 by default), whose bounds are each the exact sum of $K$ "
     "limbs. $K = 2$ and $K = 4$ are the types of two and four limbs above; every other $K$ computes with the "
     "generic kernels of `include/kairn/gen/upward_generic.hpp` ([Any number of limbs](../concepts/upward.md#any-"
     "number-of-limbs)). Each generic kernel has one statement for every number of limbs $k$ from the least it "
     "needs, with claims of their own (`gen/claims_upward_k.json`), stated in the IEEE model only, the products "
     "where $4(k-1)^2 \\le 2^p$; the statements claim soundness only: no statement says how far a bound of a result "
     "is from the exact one. The operations that call no generic kernel are the heads' kernels of one limb, the "
     "conversions of four and two limbs, or moves of limbs. [Any number of limbs](upward.md#any-number-of-limbs) "
     "says how to read their pages."),
    ("blocks", "Building blocks on T",
     "Functions of `float` and `double` (`kairn/blocks.hpp`) for a program's own tests of exactness, its own "
     "radius arithmetic, and bounds rounded down or up without changing the rounding mode. Each is one call of "
     "its kernel, whose page says what it states. All are `constexpr` but `mul_down` and `mul_up`; all round, "
     "and so are preceded by the debug build's check of the rounding mode, but `next_up` and `next_down`, which "
     "are integer operations on the bit pattern and are checked for nothing. The note of each form on its page "
     "says what constant evaluation gives."),
    ("building-blocks", "Parts of other kernels",
     "Kernels that other kernels call, and that no public operation computes on its own."),
    ("arrays", "Sums and dot products of arrays",
     "The kernels of the loops over arrays (the folds of Milestone 2) that `kairn/batch.hpp` calls: the steps "
     "of the sums and dot products, the finish of their result, the kernels of `norm_upper`, and the bounds of "
     "a sum and of a dot product as a function of the number of terms, and the kernels of the accumulator "
     "(`kairn/accumulator.hpp`). Each function on arrays calls a loop made of these, whose claims are those of "
     "the whole array ([Functions on arrays](batch.md)); a step's page states what one step claims; what is "
     "proved of an accumulator's history is on [The accumulator](accumulator.md). The operations of a ball "
     "vector ([Ball vectors](ball_vector.md)) call the steps of the dot products, their bound and the finishes "
     "in the product of polynomials, and the folds of maxima in every loop."),
    ("packed", "Vector loops: Packed and the containers",
     "`Packed<T, k>` (`kairn/packed.hpp`) holds W numbers in registers; its operations are those of `Expansion` "
     "that have a kernel, under the same names, each the packed form of that kernel, with its statement in every "
     "lane, and of one limb `+`, `-` and `*`, which call the steps of the maps of one limb on their own "
     "([Packed numbers in registers](packed.md)). `SoA<T, k>` and its views (`kairn/soa.hpp`) hold numbers as "
     "one array per limb and compute nothing ([Arrays of numbers](soa.md)). `kairn/kairn.hpp` includes neither."),
    ("maps", "Operations on arrays, entry by entry",
     "The steps of the maps of Milestone 2 (z = x + y, x - y, a x + y, x a, x c entry by entry): each is the "
     "operation of one entry, on an array the program supplies where it says so, and every element a map of "
     "`kairn/batch.hpp` writes satisfies its claims ([Functions on arrays](batch.md)). The steps of the maps on "
     "stored arrays have no caller there. The operations of a ball vector call the difference of one limb and "
     "the steps of the scaling, and `+`, `-` and `*` of `Packed<T, 1>` call the steps of one limb of the sum, the "
     "difference and the scaling on their own."),
    ("experimental", "Experimental: numbers of four limbs",
     "`Expansion<T, 4>` of `kairn/experimental/expansion4.hpp` (**EXPERIMENTAL, PARTLY VERIFIED**): an opt-in "
     "header that `kairn/kairn.hpp` does not include and that compiles only in a file that defines "
     "`KAIRN_EXPERIMENTAL_UNVERIFIED` first ([Experimental headers](../concepts/experimental.md)). The sum and the "
     "difference are proved, with Kairn's constant; the product and the square are UNVERIFIED: no proof is "
     "checked, their constants are the literature's automatic search's (the product's) or Kairn's (the square's, "
     "and the terms in $\\eta$), and the oracle tests them; the operations written by hand in the header, with no "
     "kernel (the rows below the square), are NOT VERIFIED either: argued and tested, not proved. The opt-in stands "
     "for the marker `kairn::unverified`, which does not apply to four limbs."),
    ("ball-vectors", "Ball vectors: N centers and one radius",
     "`BallVector<T, k, N>` and `BallVectorView<T, k>` (`kairn/ball_vector.hpp`, "
     "[Ball vectors](ball_vector.md)): each operation is one generated loop over the arrays of the centers, "
     "and the kernels here are parts of those loops: the radius of the result, from the largest magnitude "
     "of a center (the radius lines of the entrywise Ball operation), the guards and the finish of the "
     "constructor, the scaling by a power of two with its mask of exactness, the radius of the product of "
     "polynomials. `kairn/kairn.hpp` does not include the header."),
]

# The loops over arrays (the folds of gen/claims.json) that public operations call, each with those
# operations. The kernels a loop's description names (gen/kernels/LOOP.fold: its step, records,
# combinations, radius, bound, finish or check, and those of the folds it names as its centers or
# coefficients) are parts of it: their pages say which loop, and which operations call it, in place
# of "not yet called". tests/api/coverage.cmake checks the same loops against the runner of the
# public interface.
BV_OPS = "of `BallVector<T, %s, N>` and `BallVectorView<T, %s>` ([Ball vectors](ball_vector.md))"
LOOPS = {
    "bv_make_1": "the constructors " + BV_OPS % (1, 1),
    "bv_make_2_entry": "the constructors " + BV_OPS % (2, 2),
    "bv_neg_1": "`-x` and `neg(x, z)` " + BV_OPS % (1, 1),
    "bv_neg_2": "`-x` and `neg(x, z)` " + BV_OPS % (2, 2),
    "bv_add_1": "`x + y`, `x += y`, `add(x, y, z)` and `axpy` " + BV_OPS % (1, 1),
    "bv_add_2": "`x + y`, `x += y`, `add(x, y, z)` and `axpy` " + BV_OPS % (2, 2),
    "bv_sub_1": "`x - y`, `x -= y` and `sub(x, y, z)` " + BV_OPS % (1, 1),
    "bv_sub_2": "`x - y`, `x -= y` and `sub(x, y, z)` " + BV_OPS % (2, 2),
    "bv_scale_1": "`x * a`, `a * x`, `x *= a`, `scale(x, a, z)` and `axpy` " + BV_OPS % (1, 1),
    "bv_scale_2_entry": "`x * a`, `a * x`, `x *= a`, `scale(x, a, z)` and `axpy` " + BV_OPS % (2, 2),
    "bv_mul_pow2_1": "`ldexp` and `half` " + BV_OPS % (1, 1),
    "bv_mul_pow2_2": "`ldexp` and `half` " + BV_OPS % (2, 2),
    "bv_conv_1": "`convolution`, the product of polynomials, " + BV_OPS % (1, 1),
    "bv_conv_2": "`convolution`, the product of polynomials, " + BV_OPS % (2, 2),
    "norm_upper_1": "`norm_upper` of `SoAView<const T, 1>` ([Functions on arrays](batch.md)) and " + BV_OPS % (1, 1),
    "norm_upper_2": "`norm_upper` of `SoAView<const T, 2>` ([Functions on arrays](batch.md)) and " + BV_OPS % (2, 2),
}


def form(code, *operands, result, group=None, note=None):
    """One C++ form: the code, the type of each operand, the type of the result."""
    return {"code": code, "operands": list(operands), "result": result, "group": group, "note": note}


def page(group, title, *forms, traits=(), note=None):
    return {"group": group, "title": title, "forms": list(forms), "traits": list(traits), "note": note}


ONE = "the limb of the `Expansion<T, 1>` operand is the limb $a$"
# The experimental four-limb number (kairn/experimental/expansion4.hpp).
E4_OP = ("EXPERIMENTAL, NOT VERIFIED: the core, then the fix-up of the two-limb full kernels (infinities and NaN "
         "canonical); needs the opt-in `KAIRN_EXPERIMENTAL_UNVERIFIED` ([Experimental headers]"
         "(../concepts/experimental.md))")
E4_CONVERTED = ("EXPERIMENTAL, NOT VERIFIED: the operand of `T` (or of two limbs) converts exactly to "
                "`Expansion<T, 4>`, its later limbs zero, and the four-limb operation follows")
# The sum and the difference, proved: the header is experimental, their kernels are not unverified.
E4_OP_PROVED = ("EXPERIMENTAL header, proved kernel: the core, then the fix-up of the two-limb full kernels, "
                "taken when a limb of the core's result is not finite (infinities and NaN canonical); needs the "
                "opt-in `KAIRN_EXPERIMENTAL_UNVERIFIED` ([Experimental headers](../concepts/experimental.md))")
E4_CONVERTED_PROVED = ("EXPERIMENTAL header, proved kernel: the operand of `T` (or of two limbs) converts exactly to "
                       "`Expansion<T, 4>`, its later limbs zero, and the four-limb operation follows")
E4_COMPARE = ("EXPERIMENTAL header, proved kernel: the sign of the leading limb of the difference, exact where the "
              "difference's claims hold; `>`, `<=`, `>=` and `!=` the same; on infinities and NaN, the comparison "
              "of `T` on the leading limbs")
# The functions on arrays reach the step of their loop for every element: the page of the step says
# what each step claims; the function's claims, those of its loop, are on [Functions on
# arrays](batch.md).
STEP = "the step of the loop the function calls, once per element; not `constexpr`; rounds"
# The arithmetic of Packed<T, 1> (kairn/packed.hpp): the same kernels on their own, in each lane.
PACKED_ONE_LIMB = ("`kairn/packed.hpp`, in each lane; both operands guarded, so a product of the program is rounded "
                   "first, and a sum or difference of two zeros is $+0$ ([Packed](packed.md#one-limb)); not "
                   "`constexpr`; rounds")
PACKED_PRODUCT = ("`kairn/packed.hpp`, in each lane, $a$ being `y`; the opaque product, so an exact zero product is "
                  "$+0$ ([Packed](packed.md#one-limb)); not `constexpr`; rounds")
STEP_ORDER = STEP + "; in the lane order of the build, or, with `kairn::sequential`, in the sequential order"
# (S1) kairn::sum_square(x) is kairn::dot(x, x), the forms on the dot product's pages.
SUM_SQUARE = ("`dot(x, x)`: the dot product's loop with `x` as both factors, its claims with $y = x$, the term "
              "$\\tau$ included; " + STEP_ORDER)
# The notes of the building blocks on T: whether constant evaluation has them, with what, and that
# they round.
SAME_BITS = "`constexpr`, with the same bits in constant evaluation; rounds"
SAME_VALUES = ("`constexpr`, with the same values in constant evaluation (a zero result can differ in sign); "
               "rounds")
GUARDED = "; the operands are guarded ([rule R3](../developer/architecture.md#the-kernel-ir))"
CONVERTED = "the limb is converted to `Expansion<T, 1>` first, exactly"
POINT = "the point is the ball of radius 0 its constructor makes"
# The notes of the interval operations: whether constant evaluation has them, and whether they round.
NOT_CONSTEXPR_INTERVAL = "rounds; not `constexpr`: its code is where `KAIRN_ENCLOSURE_CODE` puts it"
EXACT_INTERVAL = "`constexpr`; does not round"
ROUNDS_CONSTEXPR = "`constexpr`; rounds, and is preceded by the debug build's check of the rounding mode"
# The exact operations of numbers (S1): the roundings to an integer round inside, a sum with 2^(p-1).
INTEGER_ONE = ("`constexpr` for a finite $x$ (of an infinity or a NaN a step may compute a NaN, which compilers "
               "refuse in constant evaluation); rounds inside, and is preceded by the debug build's check of the "
               "rounding mode")
INTEGER_TWO = INTEGER_ONE
EXTREME_ONE = ("`constexpr`; its only rounded operation is the guard of the result, whose value is the operand under "
               "every rounding mode (only the sign of a zero depends on the mode)")
EXTREME_TWO = "`constexpr`; does not round: the result is an operand, copied"
TO_TWO_LIMBS = "each value of `T` converted to `Expansion<T, 2>` first, exactly (`make_2`)"
# The constructors of two limbs from numbers of two limbs the program gives, which guard every limb
# (ball_make_2_entry, interval_make_2_entry: rule R3, the owner's decision of 2026-11-23 for the ball).
LIMBS_GUARDED = ("every limb guarded ([rule R3](../developer/architecture.md#the-kernel-ir)): of the values "
                 "given, a limb $-0$ coming back $+0$, but in constant evaluation, where the guard is not "
                 "applied (with MSVC it may stay $-0$: the compiler removes the addition of zero where it "
                 "packs two guards; the value is unchanged); since 0.3.1 (0.3.0 kept the limbs as given, "
                 "bit for bit)")
CORE = "the finite core: no fix-up of infinities and NaN"
# The scaling of a two-limb number by a power of two in constant evaluation: its kernels compute only
# opaque products, which constant evaluation computes as plain products with the same values.
SCALING_CONSTEXPR = ("`constexpr`, the steps included, with the same values in constant evaluation "
                     "([the rule of the product](../developer/architecture.md#the-kernel-ir)); rounds")
# The constructors of an interval and of a ball from their limbs, which pass each limb through the
# guard of make_2 or make_2_limbs ([One enclosure interface](enclosure.md#limbs)).
FROM_LIMBS = ("`%s::from_limbs(p)`, `p` pointing to the limbs as they were read (the bounds' or the center's, "
              "then the radius); the limbs of a canonical set, checked when `KAIRN_CHECKS` is 1; the round trip "
              "gives every limb back but the sign of a zero and the payload of a NaN "
              "([One enclosure interface](enclosure.md#limbs))")
# The constructors from two bounds that an interval and a ball share by name (Interval(a, b) is
# [a, b], Ball(a, b) the ball of center a and radius b: from_bounds is the one spelling of both).
FROM_BOUNDS_INTERVAL = ("`Interval<T, %s>::from_bounds(lo, hi)`, the same set as `Interval(lo, hi)`, under the name "
                        "`Ball` has too ([One enclosure interface](enclosure.md#the-interface))")
FROM_BOUNDS_BALL = ("`Ball<T, %s>::from_bounds(lo, hi)`, the same ball as `from_interval(lo, hi)`, under the name "
                    "`Interval` has too ([One enclosure interface](enclosure.md#the-interface)); the bounds are "
                    "guarded ([rule R3](../developer/architecture.md#the-kernel-ir))")
# The notes of the enclosure interface of stage B2 ([One enclosure interface](enclosure.md)).
ROUNDS = "rounds, and is preceded by the debug build's check of the rounding mode; not `constexpr`"
WHOLE = "IEEE 1788 calls it `isEntire`; the name is `Ball`'s"
MEMBER_EXACT = "as a `Trit`: yes or no, never unknown"
OPPOSITE = "the answer of `equal(X, Y)` with yes and no exchanged"
POINT_TWO = ("the point made a number of two limbs by `make_2` first, exactly: a composition of two proved "
             "kernels, not machine-checked as one statement")
MIDRAD_TWICE = "computes the whole kernel, as the other does: `X.mid_rad()` gives both from one call"
SPLIT_POINT = "they meet at a point of $X$, which is not claimed to be the midpoint"
HULL_NOTE = "contains both, not claimed the smallest; with an empty operand, the other as it is"
INTERSECTION_NOTE = ("contains the common members, not claimed the smallest nor inside either; with the whole line "
                     "as an operand, the other as it is")
BALL_SPLIT = "covers $[c - r, c]$ and $[c, c + r]$; the parts are not claimed inside $X$, nor smaller than $X$"
# The products that guard their operands, which are factors of a fused operation (rule R3).
FACTORS = "; the operands are guarded, as factors of a fused operation ([rule R3](../developer/architecture.md#the-kernel-ir))"
# The steps of ldexp beyond the powers of two of T are written in the header, not generated
# (deviation 17 of docs/developer/design/phase0/decisions.md): every page that shows such a form
# says so in these words.
COMPOSITION = ("argued and tested but not machine-checked "
               "([What holds today](../getting-started/guarantees.md#overflow-and-non-finite-values))")
# The round-up interval (kairn/upward.hpp, namespace kairn::upward): its interval and the views of
# its functions on arrays, written and read. The C++ text of a page says what each name is.
U = "upward::Interval<T>"
UW = "upward::View<T>"
UR = "upward::View<const T>"
UPWARD_CONCEPT_PAGE = "../concepts/upward.md"
UPWARD_EXACT = "exact: does not round, the same result in every rounding mode; not `constexpr`"
UPWARD_ROUNDS = ("rounds upward: only inside an upward scope ([The scopes](" + UPWARD_CONCEPT_PAGE + "#the-scopes)); "
                 "not `constexpr`")
UPWARD_EXCHANGED = "the operands exchanged"
# Stage S3 (version 0.15.0): the quotient and the root of a round-up interval go through the default
# type's kernel, between the conversions, to nearest inside a scope of their own (the owner's decision
# of 2026-12-17, "Straightforward, then measure").
UPWARD_THROUGH_DEFAULT = ("`kairn/upward.hpp`: the default interval's %s between the exact conversions "
                          "([upward_to_interval_1](upward_to_interval_1.md), "
                          "[upward_from_interval_1](upward_from_interval_1.md)), computed to nearest "
                          "inside a scope of its own that writes the control register on entry and on exit; the same "
                          "set as `Interval<T, 1>`'s but for the sign of a zero bound, one theorem "
                          "(`upward_%s_1_contains`); %s" + UPWARD_ROUNDS)
UPWARD_COMPOSED = ("a composition through an exact negation, argued and not machine-checked as one statement "
                   "([What is not machine-checked](../concepts/correctness.md#what-is-not-machine-checked))")
UPWARD_ARRAYS = ("a function on arrays, called by its qualified name (`kairn::upward::add` and the others): element by "
                 "element on views of two plain arrays, the upper bounds and the negated lower bounds, with the "
                 "kernel's form on arrays; it holds its own scope, so it may be called where the mode is to nearest; "
                 "the views have the same length; `z` has, for each view read, the same two arrays (in place) or "
                 "none that overlaps them, and its own two do not overlap ([The functions on arrays](" + UPWARD_CONCEPT_PAGE + "#the-functions-on-arrays)); not `constexpr`")

# The functions of a set of stage S1 on a ball (interval.hpp): through the interval of the ball,
# Ball(f(Interval(X))), each conversion a proved kernel.
def ball_through(k, select=False, constexpr=True):
    text = ("of a ball: through its interval, between [`ball_to_interval_%d`](ball_to_interval_%d.md) and "
            "[`interval_to_ball_%d`](interval_to_ball_%d.md); contains the image of the members by composition of "
            "proved kernels, not one statement" % (k, k, k, k))
    if select:
        text += ("; an operand itself (for `abs`, $X$ or $-X$) where the order is certain, decided by "
                 "[`interval_rel_precedes_%d`](interval_rel_precedes_%d.md)" % (k, k))
    if k == 2:
        text += "; the conversions of two limbs widen each bound by a few $u^2$, so a rounding may gain an integer"
    return text + "; rounds (the conversions); " + ("`constexpr`" if k == 1 and constexpr else "not `constexpr`")


KERNELS = {
    # --- Constructors ---------------------------------------------------------------------------
    "make_2": page(
        "construction", "A two-limb number from a value of T",
        form("Expansion<T, 2>(a)", T, result=E2, note="implicit"),
        form("Expansion<T, 2>(a)", E1, result=E2, note="implicit; " + ONE),
        form("from_limbs(p)", "T*", result=I1, note=FROM_LIMBS % "Interval<T, 1>" + "; each bound through `make_2`, "
             "of which the leading limb is kept, the bound itself; `constexpr`; checks the rounding mode "
             "for one limb and for two"),
        form("from_limbs(p)", "T*", result="Ball<T, K>", note=FROM_LIMBS % "Ball<T, K>" + "; the radius, and a center "
             "of one limb, through `make_2`, of which the leading limb is kept, the value itself; `constexpr`; checks "
             "the rounding mode for one limb and for two"),
    ),
    "make_2_limbs": page(
        "construction", "A two-limb number from its limbs",
        form("from_limbs(p)", "T*", result=E2,
             note="`Expansion<T, 2>::from_limbs(p)`, with `p` pointing to the two limbs; checked when "
                  "`KAIRN_CHECKS` is 1"),
        form("from_limbs_unchecked(p)", "T*", result=E2, note="the same, never checked"),
        form("from_limbs(p)", "T*", result=I2, note=FROM_LIMBS % "Interval<T, 2>" + "; each bound through "
             "`make_2_limbs`; `constexpr`; rounds (the test of a canonical bound), and is preceded by the debug "
             "build's check of the rounding mode"),
        form("from_limbs(p)", "T*", result=B2, note=FROM_LIMBS % "Ball<T, 2>" + "; the center through `make_2_limbs`, "
             "the radius through `make_2`; `constexpr`; rounds (the test of a canonical center), and is preceded by "
             "the debug build's check of the rounding mode"),
        form("Expansion<T, 2>(r)", "SumAndError<T>", result=E2,
             note="explicit: the result `r` of `two_sum` or `fast_two_sum` as the pair (`r.sum`, `r.error`), "
                  "through `from_limbs_unchecked`; canonical, of value $a + b$ exactly, when both members are "
                  "finite, which a debug build checks ([`two_sum_entry`](two_sum_entry.md) says when)"),
    ),
    "ball_make_1": page(
        "construction", "A ball from a one-limb center and a radius",
        form("Ball<T, 1>(c, r)", E1, T, result=B1),
        form("Ball<T, 1>(c)", E1, result=B1, note="implicit: the point $c$, radius 0"),
        form("Ball<T, 1>(a)", T, result=B1, note="implicit: the point $a$, radius 0"),
        form("Ball<T, 1>(q)", "Constant<Expansion<T, 1>>", result=B1,
             note="explicit: center `q.value`, radius `q.error`, for `q` a result of `rational` or `integer`; "
                  "`constexpr`; does not round"),
    ),
    "ball_make_2": page(
        "construction", "A ball from a two-limb center that a kernel wrote, and a radius",
        form("Ball<T, 2>(a)", T, result=B2,
             note="implicit: the point $a$, radius 0, with the center made by `make_2` first, whose limbs are "
                  "not guarded again; also `A.ball()` of an accumulator of two limbs, on its running sum"),
    ),
    "ball_make_2_entry": page(
        "construction", "A ball from a two-limb center that the program gives, each limb guarded, and a radius",
        form("Ball<T, 2>(c, r)", E2, T, result=B2, note=LIMBS_GUARDED),
        form("Ball<T, 2>(c, r)", T, T, result=B2,
             note="the center converted to `Expansion<T, 2>` first (`make_2`), then " + LIMBS_GUARDED),
        form("Ball<T, 2>(c)", E2, result=B2, note="implicit: the point $c$, radius 0; " + LIMBS_GUARDED),
        form("Ball<T, 2>(q)", "Constant<Expansion<T, 2>>", result=B2,
             note="explicit: center `q.value`, radius `q.error`, for `q` a result of `rational` or `integer`: "
                  "how to multiply a ball by $1/s$, `X * Ball<T, 2>(rational<Expansion<T, 2>>(1, s))`, until "
                  "Kairn has a division; `constexpr`; its check of the center rounds"),
    ),
    # --- One limb -----------------------------------------------------------------------------
    "add_1_1": page(
        "arithmetic", "Sum and difference, one limb",
        form("a + b", E1, E1, result=E1),
        form("a += b", E1, E1, result=E1),
        form("a + b", E1, T, result=E1, note=CONVERTED),
        form("a + b", T, E1, result=E1, note=CONVERTED),
        form("add_fast(a, b)", E1, E1, result=E1),
        form("a - b", E1, E1, result=E1, note="the sum $a + (-b)$: negating $b$ is exact"),
        form("a -= b", E1, E1, result=E1, note="the sum $a + (-b)$"),
        form("a - b", E1, T, result=E1, note="the sum $a + (-b)$; " + CONVERTED),
        form("a - b", T, E1, result=E1, note="the sum $a + (-b)$; " + CONVERTED),
        form("finite::add(a, b)", E1, E1, result=E1, group="finite", note="the operator itself"),
        form("finite::add(a, b)", E1, T, result=E1, group="finite"),
        form("finite::add(a, b)", T, E1, result=E1, group="finite"),
        form("finite::sub(a, b)", E1, E1, result=E1, group="finite", note="the sum $a + (-b)$"),
        form("finite::sub(a, b)", E1, T, result=E1, group="finite"),
        form("finite::sub(a, b)", T, E1, result=E1, group="finite"),
        form("finite::add_fast(a, b)", E1, E1, result=E1, group="finite"),
        traits=["traits<T>::add", "traits<T>::add_limb", "traits<T>::add_fast", "traits<T>::sub",
                "traits<T>::sub_limb"],
        note="The code is one addition of `T`; as for `T`, a compiler that contracts may fuse it "
             "with a product it sees ([One limb](../getting-started/guarantees.md#one-limb)).",
    ),
    "mul_1_1": page(
        "arithmetic", "Product, one limb",
        form("a * b", E1, E1, result=E1),
        form("a *= b", E1, E1, result=E1),
        form("square(a)", E1, result=E1, note="$a \\cdot a$: both operands $a$"),
        form("a * b", E1, T, result=E1, note=CONVERTED),
        form("a * b", T, E1, result=E1, note=CONVERTED),
        form("ldexp(a, n)", E1, "int", result=E1, group="scaling",
             note="$b = 2^n$, for every `n`: when $2^n$ is not a number of `T`, two or three products by "
                  "powers of two of `T`, of which only one rounds; that their composition gives "
                  "$\\mathrm{RN}(2^n a)$, the result of `std::ldexp`, is " + COMPOSITION),
        form("half(a)", E1, result=E1, group="scaling", note="$b = 1/2$"),
        form("finite::mul(a, b)", E1, E1, result=E1, group="finite", note="the operator itself"),
        form("finite::mul(a, b)", E1, T, result=E1, group="finite"),
        form("finite::mul(a, b)", T, E1, result=E1, group="finite"),
        form("finite::ldexp(a, n)", E1, "int", result=E1, group="finite", note="`ldexp(a, n)` itself"),
        traits=["traits<T>::mul", "traits<T>::mul_limb", "traits<T>::ldexp"],
        note="The code is one product of `T`; as for `T`, a compiler that contracts may fuse it "
             "with an addition it sees ([One limb](../getting-started/guarantees.md#one-limb)).",
    ),
    # --- Two limbs: arithmetic, the full kernels -----------------------------------------------
    "add_2_2_full": page(
        "arithmetic", "Sum of two two-limb numbers",
        form("x + y", E2, E2, result=E2),
        form("x += y", E2, E2, result=E2),
    ),
    "add_2_1_full": page(
        "arithmetic", "Sum of a two-limb number and a limb",
        form("x + a", E2, T, result=E2),
        form("a + x", T, E2, result=E2),
        form("x += a", E2, T, result=E2),
        form("x + y", E2, E1, result=E2, note=ONE),
        form("y + x", E1, E2, result=E2, note=ONE),
        form("x += y", E2, E1, result=E2, note=ONE),
    ),
    "sub_2_2_full": page(
        "arithmetic", "Difference of two two-limb numbers",
        form("x - y", E2, E2, result=E2),
        form("x -= y", E2, E2, result=E2),
    ),
    "sub_2_1_full": page(
        "arithmetic", "A two-limb number minus a limb",
        form("x - a", E2, T, result=E2),
        form("x -= a", E2, T, result=E2),
        form("x - y", E2, E1, result=E2, note=ONE),
        form("x -= y", E2, E1, result=E2, note=ONE),
    ),
    "sub_1_2_full": page(
        "arithmetic", "A limb minus a two-limb number",
        form("a - y", T, E2, result=E2),
        form("x - y", E1, E2, result=E2, note="the limb of the `Expansion<T, 1>` operand is the limb $a$"),
    ),
    "mul_2_2_full": page(
        "arithmetic", "Product of two two-limb numbers",
        form("x * y", E2, E2, result=E2),
        form("x *= y", E2, E2, result=E2),
    ),
    # Stage S1: square.
    "sqr_2_full": page(
        "arithmetic", "Square of a two-limb number",
        form("square(x)", E2, result=E2, note="not `constexpr`; a kernel of its own: one rounding below the "
             "leading product where `x * x` has four"),
    ),
    "sqr_2": page("building-blocks", "Square of a two-limb number, the core of `square(x)`"),
    "mul_2_1_full_entry": page(
        "arithmetic", "Product of a two-limb number and a limb",
        form("x * a", E2, T, result=E2),
        form("a * x", T, E2, result=E2),
        form("x *= a", E2, T, result=E2),
        form("x * y", E2, E1, result=E2, note=ONE),
        form("y * x", E1, E2, result=E2, note=ONE),
        form("x *= y", E2, E1, result=E2, note=ONE),
    ),
    "add_fast_2_2_full": page(
        "arithmetic", "Fast sum of two two-limb numbers",
        form("add_fast(x, y)", E2, E2, result=E2),
    ),
    "neg_2": page(
        "arithmetic", "Negation, two limbs",
        form("-x", E2, result=E2),
    ),
    "abs_2": page(
        "arithmetic", "Absolute value, two limbs",
        form("abs(x)", E2, result=E2),
    ),
    # Stage S1: the roundings to an integer, the minimum and the maximum.
    "floor_1": page(
        "integers", "Floor, one limb",
        form("floor(x)", E1, result=E1, note=INTEGER_ONE),
    ),
    "floor_2": page(
        "integers", "Floor, two limbs",
        form("floor(x)", E2, result=E2, note=INTEGER_TWO),
    ),
    "ceil_1": page(
        "integers", "Ceiling, one limb",
        form("ceil(x)", E1, result=E1, note=INTEGER_ONE),
    ),
    "ceil_2": page(
        "integers", "Ceiling, two limbs",
        form("ceil(x)", E2, result=E2, note=INTEGER_TWO),
    ),
    "trunc_1": page(
        "integers", "Truncation, one limb",
        form("trunc(x)", E1, result=E1, note=INTEGER_ONE),
    ),
    "trunc_2": page(
        "integers", "Truncation, two limbs",
        form("trunc(x)", E2, result=E2, note=INTEGER_TWO),
    ),
    "round_away_1": page(
        "integers", "Rounding to the nearest integer, ties away from zero, one limb",
        form("round(x)", E1, result=E1, note=INTEGER_ONE),
    ),
    "round_away_2": page(
        "integers", "Rounding to the nearest integer, ties away from zero, two limbs",
        form("round(x)", E2, result=E2, note=INTEGER_TWO),
    ),
    "round_even_1": page(
        "integers", "Rounding to the nearest integer, ties to even, one limb",
        form("roundeven(x)", E1, result=E1, note=INTEGER_ONE),
    ),
    "round_even_2": page(
        "integers", "Rounding to the nearest integer, ties to even, two limbs",
        form("roundeven(x)", E2, result=E2, note=INTEGER_TWO),
    ),
    "min_1_1": page(
        "integers", "Minimum, one limb",
        form("min(x, y)", E1, E1, result=E1, note=EXTREME_ONE),
    ),
    "max_1_1": page(
        "integers", "Maximum, one limb",
        form("max(x, y)", E1, E1, result=E1, note=EXTREME_ONE),
    ),
    "min_2_2": page(
        "integers", "Minimum, two limbs",
        form("min(x, y)", E2, E2, result=E2, note=EXTREME_TWO),
    ),
    "max_2_2": page(
        "integers", "Maximum, two limbs",
        form("max(x, y)", E2, E2, result=E2, note=EXTREME_TWO),
    ),
    # --- Two limbs: the finite cores, kairn::finite ---------------------------------------------
    "add_2_2": page(
        "finite", "Sum of two two-limb numbers, finite core",
        form("finite::add(x, y)", E2, E2, result=E2, note=CORE),
        traits=["traits<Expansion<T, 2>>::add"],
    ),
    "add_2_1": page(
        "finite", "Sum of a two-limb number and a limb, finite core",
        form("finite::add(x, a)", E2, T, result=E2, note=CORE),
        form("finite::add(a, x)", T, E2, result=E2),
        form("finite::add(x, y)", E2, E1, result=E2, note=ONE),
        form("finite::add(y, x)", E1, E2, result=E2, note=ONE),
        traits=["traits<Expansion<T, 2>>::add_limb"],
    ),
    "sub_2_2": page(
        "finite", "Difference of two two-limb numbers, finite core",
        form("finite::sub(x, y)", E2, E2, result=E2, note=CORE),
        traits=["traits<Expansion<T, 2>>::sub"],
    ),
    "sub_2_1": page(
        "finite", "A two-limb number minus a limb, finite core",
        form("finite::sub(x, a)", E2, T, result=E2, note=CORE),
        form("finite::sub(x, y)", E2, E1, result=E2, note=ONE),
        traits=["traits<Expansion<T, 2>>::sub_limb"],
    ),
    "sub_1_2": page(
        "finite", "A limb minus a two-limb number, finite core",
        form("finite::sub(a, y)", T, E2, result=E2, note=CORE),
        form("finite::sub(x, y)", E1, E2, result=E2, note="the limb of the `Expansion<T, 1>` operand is the limb $a$"),
        traits=["traits<Expansion<T, 2>>::sub_limb"],
    ),
    "mul_2_2": page(
        "finite", "Product of two two-limb numbers, finite core",
        form("finite::mul(x, y)", E2, E2, result=E2, note=CORE),
        traits=["traits<Expansion<T, 2>>::mul"],
    ),
    "mul_2_1_entry": page(
        "finite", "Product of a two-limb number and a limb, finite core",
        form("finite::mul(x, a)", E2, T, result=E2, note=CORE + FACTORS),
        form("finite::mul(a, x)", T, E2, result=E2),
        form("finite::mul(x, y)", E2, E1, result=E2, note=ONE),
        form("finite::mul(y, x)", E1, E2, result=E2, note=ONE),
    ),
    "add_fast_2_2": page(
        "finite", "Fast sum of two two-limb numbers, finite core",
        form("finite::add_fast(x, y)", E2, E2, result=E2, note=CORE),
        traits=["traits<Expansion<T, 2>>::add_fast"],
    ),
    "mul_pow2_2": page(
        "finite", "Scaling a two-limb number by a power of two, finite core",
        form("finite::ldexp(x, n)", E2, "int", result=E2,
             note=CORE + "; $c = 2^n$, for every `n`: when $2^n$ is not a number of `T`, two or three calls, "
                         "as for `ldexp`, whose composition is " + COMPOSITION + "; " + SCALING_CONSTEXPR),
        traits=["traits<Expansion<T, 2>>::ldexp"],
    ),
    # --- Two limbs: comparisons ----------------------------------------------------------------
    "lt_2_2": page(
        "comparisons", "Less than, two two-limb numbers",
        form("x < y", E2, E2, result="bool"),
        form("y > x", E2, E2, result="bool"),
        form("x <=> y", E2, E2, result="std::partial_ordering",
             note="less where `x < y`, greater where `y < x`, equivalent where `x == y` (`eq_2_2`), unordered "
                  "otherwise, which is when an operand is a NaN"),
    ),
    "le_2_2": page(
        "comparisons", "At most, two two-limb numbers",
        form("x <= y", E2, E2, result="bool"),
        form("y >= x", E2, E2, result="bool"),
    ),
    "eq_2_2": page(
        "comparisons", "Equality, two two-limb numbers",
        form("x == y", E2, E2, result="bool"),
        form("x != y", E2, E2, result="bool", note="the negation of `x == y`"),
        form("x <=> y", E2, E2, result="std::partial_ordering",
             note="equivalent where `x == y`, after `x < y` and `y < x` (`lt_2_2`)"),
    ),
    "lt_2_1": page(
        "comparisons", "A two-limb number less than a limb",
        form("x < a", E2, T, result="bool"),
        form("a > x", T, E2, result="bool"),
        form("x < y", E2, E1, result="bool", note=ONE),
        form("y > x", E1, E2, result="bool", note=ONE),
        form("sign(x)", E2, result="int", note="$a = 0$: $-1$ where $x < 0$, after $0 < x$ (`lt_1_2`); $0$ for a "
                                                "zero and a NaN"),
    ),
    "le_2_1": page(
        "comparisons", "A two-limb number at most a limb",
        form("x <= a", E2, T, result="bool"),
        form("a >= x", T, E2, result="bool"),
        form("x <= y", E2, E1, result="bool", note=ONE),
        form("y >= x", E1, E2, result="bool", note=ONE),
    ),
    "eq_2_1": page(
        "comparisons", "A two-limb number equal to a limb",
        form("x == a", E2, T, result="bool"),
        form("a == x", T, E2, result="bool"),
        form("x != a", E2, T, result="bool", note="the negation of `x == a`"),
        form("a != x", T, E2, result="bool", note="the negation of `a == x`"),
        form("x == y", E2, E1, result="bool", note=ONE),
        form("y == x", E1, E2, result="bool", note=ONE),
        form("x != y", E2, E1, result="bool", note="the negation of `x == y`; " + ONE),
        form("y != x", E1, E2, result="bool", note="the negation of `y == x`; " + ONE),
    ),
    "lt_1_2": page(
        "comparisons", "A limb less than a two-limb number",
        form("a < y", T, E2, result="bool"),
        form("y > a", E2, T, result="bool"),
        form("x < y", E1, E2, result="bool", note="the limb of the `Expansion<T, 1>` operand is the limb $a$"),
        form("y > x", E2, E1, result="bool", note="the limb of the `Expansion<T, 1>` operand is the limb $a$"),
        form("sign(y)", E2, result="int", note="$a = 0$: $+1$ where $0 < y$, and $-1$ where $y < 0$ (`lt_2_1`); $0$ "
                                                "for a zero and a NaN"),
    ),
    "le_1_2": page(
        "comparisons", "A limb at most a two-limb number",
        form("a <= y", T, E2, result="bool"),
        form("y >= a", E2, T, result="bool"),
        form("x <= y", E1, E2, result="bool", note="the limb of the `Expansion<T, 1>` operand is the limb $a$"),
        form("y >= x", E2, E1, result="bool", note="the limb of the `Expansion<T, 1>` operand is the limb $a$"),
    ),
    # --- Two limbs: conversions ----------------------------------------------------------------
    "to_nearest_2": page(
        "conversions", "Rounding to nearest",
        form("to_nearest(x)", E2, result=T),
        form("Expansion<T, 1>(x)", E2, result=E1, note="explicit: the leading limb"),
    ),
    "to_down_2": page(
        "conversions", "Rounding down",
        form("to_down(x)", E2, result=T),
        form("X.lower_as<T>()", I2, result=T, group="intervals",
             note="the lower bound of an interval of two limbs, rounded down: $x$ is the bound; " + EXACT_INTERVAL),
    ),
    "to_up_2": page(
        "conversions", "Rounding up",
        form("to_up(x)", E2, result=T),
        form("X.upper_as<T>()", I2, result=T, group="intervals",
             note="the upper bound of an interval of two limbs, rounded up: $x$ is the bound; " + EXACT_INTERVAL),
    ),
    "abs_upper_2": page(
        "conversions", "Upper bound of the magnitude",
        form("abs_upper(x)", E2, result=T),
    ),
    # --- Two limbs: scaling --------------------------------------------------------------------
    "mul_pow2_2_full": page(
        "scaling", "Scaling a two-limb number by a power of two",
        form("ldexp(x, n)", E2, "int", result=E2,
             note="$c = 2^n$, for every `n`: when $2^n$ is not a number of `T`, two or three calls, "
                  "whose composition is " + COMPOSITION + "; " + SCALING_CONSTEXPR),
        form("half(x)", E2, result=E2, note="$c = 1/2$; " + SCALING_CONSTEXPR),
    ),
    # --- Balls ---------------------------------------------------------------------------------
    "ball_add_1_full": page(
        "ball", "Sum of balls, one-limb center",
        form("X + Y", B1, B1, result=B1),
        form("X += Y", B1, B1, result=B1),
        form("X + a", B1, T, result=B1, note=POINT),
        form("a + X", T, B1, result=B1, note=POINT),
        form("X + c", B1, E1, result=B1, note=POINT),
        form("c + X", E1, B1, result=B1, note=POINT),
        form("X += a", B1, T, result=B1, note=POINT),
        form("X += c", B1, E1, result=B1, note=POINT),
    ),
    "ball_add_2_full": page(
        "ball", "Sum of balls, two-limb center",
        form("X + Y", B2, B2, result=B2),
        form("X += Y", B2, B2, result=B2),
        form("X + a", B2, T, result=B2, note=POINT),
        form("a + X", T, B2, result=B2, note=POINT),
        form("X + c", B2, E2, result=B2, note=POINT),
        form("c + X", E2, B2, result=B2, note=POINT),
        form("X += a", B2, T, result=B2, note=POINT),
        form("X += c", B2, E2, result=B2, note=POINT),
    ),
    "ball_sub_1_full": page(
        "ball", "Difference of balls, one-limb center",
        form("X - Y", B1, B1, result=B1),
        form("X -= Y", B1, B1, result=B1),
        form("X - a", B1, T, result=B1, note=POINT),
        form("a - X", T, B1, result=B1, note=POINT),
        form("X - c", B1, E1, result=B1, note=POINT),
        form("c - X", E1, B1, result=B1, note=POINT),
        form("X -= a", B1, T, result=B1, note=POINT),
        form("X -= c", B1, E1, result=B1, note=POINT),
    ),
    "ball_sub_2_full": page(
        "ball", "Difference of balls, two-limb center",
        form("X - Y", B2, B2, result=B2),
        form("X -= Y", B2, B2, result=B2),
        form("X - a", B2, T, result=B2, note=POINT),
        form("a - X", T, B2, result=B2, note=POINT),
        form("X - c", B2, E2, result=B2, note=POINT),
        form("c - X", E2, B2, result=B2, note=POINT),
        form("X -= a", B2, T, result=B2, note=POINT),
        form("X -= c", B2, E2, result=B2, note=POINT),
    ),
    "ball_mul_1_full": page(
        "ball", "Product of balls, one-limb center",
        form("X * Y", B1, B1, result=B1),
        form("X *= Y", B1, B1, result=B1),
    ),
    "ball_mul_2_full": page(
        "ball", "Product of balls, two-limb center",
        form("X * Y", B2, B2, result=B2),
        form("X *= Y", B2, B2, result=B2),
        form("X * c", B2, E2, result=B2, note=POINT),
        form("c * X", E2, B2, result=B2, note=POINT),
    ),
    "ball_scale_1_full": page(
        "ball", "A ball times a limb, one-limb center",
        form("X * a", B1, T, result=B1),
        form("a * X", T, B1, result=B1),
        form("X *= a", B1, T, result=B1),
        form("X * c", B1, E1, result=B1, note="the limb of the `Expansion<T, 1>` operand is the scalar $a$"),
        form("c * X", E1, B1, result=B1, note="the limb of the `Expansion<T, 1>` operand is the scalar $a$"),
    ),
    "ball_scale_2_full_entry": page(
        "ball", "A ball times a limb, two-limb center",
        form("X * a", B2, T, result=B2),
        form("a * X", T, B2, result=B2),
        form("X *= a", B2, T, result=B2),
    ),
    "ball_neg_1": page(
        "ball", "Negation of a ball, one-limb center",
        form("-X", B1, result=B1),
    ),
    "ball_neg_2": page(
        "ball", "Negation of a ball, two-limb center",
        form("-X", B2, result=B2),
    ),
    # --- The finite cores of the Ball operations: entry kernels no public operation calls yet ---
    "ball_add_1": page("ball", "Sum of balls, one-limb center, finite core"),
    "ball_add_2": page("ball", "Sum of balls, two-limb center, finite core"),
    "ball_sub_1": page("ball", "Difference of balls, one-limb center, finite core"),
    "ball_sub_2": page("ball", "Difference of balls, two-limb center, finite core"),
    "ball_mul_1": page("ball", "Product of balls, one-limb center, finite core"),
    "ball_mul_2": page("ball", "Product of balls, two-limb center, finite core"),
    "ball_scale_1": page("ball", "A ball times a limb, one-limb center, finite core"),
    "ball_scale_2": page("ball", "A ball times a limb, two-limb center, finite core"),
    "ball_scale_2_full": page("building-blocks", "A ball times a limb, two-limb center, its factor unguarded"),
    # --- Milestone 2: the scaling of a ball by a power of two ----------------------------------
    "ball_mul_pow2_1": page("ball", "A ball times a power of two, one-limb center, finite core"),
    "ball_mul_pow2_2": page("ball", "A ball times a power of two, two-limb center, finite core"),
    "ball_mul_pow2_1_full": page(
        "ball", "A ball times a power of two, one-limb center",
        form("ldexp(X, n)", B1, "int", result=B1, group="scaling",
             note="$c = 2^n$, for every `n`: when $2^n$ is not a number of `T`, two or three calls, whose "
                  "composition is " + COMPOSITION + "; not `constexpr` yet"),
        form("half(X)", B1, result=B1, group="scaling", note="$c = 1/2$; not `constexpr` yet"),
    ),
    "ball_mul_pow2_2_full": page(
        "ball", "A ball times a power of two, two-limb center",
        form("ldexp(X, n)", B2, "int", result=B2, group="scaling",
             note="$c = 2^n$, for every `n`: when $2^n$ is not a number of `T`, two or three calls, whose "
                  "composition is " + COMPOSITION + "; not `constexpr` yet"),
        form("half(X)", B2, result=B2, group="scaling", note="$c = 1/2$; not `constexpr` yet"),
    ),
    # --- Milestone 2: the building blocks on T (kairn/blocks.hpp) ---------------------------------
    "two_sum_entry": page(
        "blocks", "TwoSum on values of the program",
        form("two_sum(a, b)", T, T, result="SumAndError<T>",
             note=SAME_VALUES + GUARDED + "; `r.sum` is $s$ and `r.error` is $e$; `Expansion<T, 2>(r)` is the "
                  "pair as a number, canonical when both are finite: for finite $a$, $b$ whose sum does not "
                  "overflow and $\\lvert b\\rvert < \\Omega$ (with $b = \\pm\\Omega$ the error term can be a NaN "
                  "although the sum is finite)"),
    ),
    "fast_two_sum_entry": page(
        "blocks", "Fast2Sum on values of the program",
        form("fast_two_sum(a, b)", T, T, result="SumAndError<T>",
             note=SAME_VALUES + GUARDED + "; requires $\\lvert a\\rvert \\ge \\lvert b\\rvert$, which a debug build "
                  "checks; without it the sum is still $\\mathrm{RN}(a + b)$ and the error term a number of `T`, "
                  "but their sum need not be $a + b$"),
    ),
    "two_prod_entry": page(
        "blocks", "TwoProd on values of the program",
        form("two_prod(a, b)", T, T, result="ProductAndError<T>",
             note="`constexpr`, through Dekker's product ([`two_prod_dekker`](two_prod_dekker.md)) in constant "
                  "evaluation; not a constant expression on finite operands on which an operation of Dekker's "
                  "product overflows (a program that needs one does not compile; the message names "
                  "`two_prod_overflows_in_constant_evaluation`, or with GCC the operation): it is one when "
                  "$\\lvert a\\rvert, \\lvert b\\rvert \\le 2^{996}$ and $\\lvert ab\\rvert \\le 2^{1023}$ "
                  "($2^{115}$ and $2^{127}$ for `float`), a sufficient condition, not an exact one; where it is "
                  "one, the same values when the product is exact, each its own error term below the threshold; "
                  "rounds; `r.product` is $p$ and `r.error` is $e$" + FACTORS),
    ),
    "next_up": page(
        "blocks", "The next number of T above a value",
        form("next_up(a)", T, result=T,
             note="`constexpr`, with the same bits in constant evaluation; does not round: an integer operation "
                  "on the bit pattern, checked for nothing"),
    ),
    "next_down": page(
        "blocks", "The next number of T below a value",
        form("next_down(a)", T, result=T,
             note="`constexpr`, with the same bits in constant evaluation; does not round: an integer operation "
                  "on the bit pattern, checked for nothing"),
    ),
    "radd_entry": page(
        "blocks", "An upper bound of a sum, for radii, on values of the program",
        form("radd(a, b)", T, T, result=T, note=SAME_BITS + GUARDED),
    ),
    "rmul": page(
        "blocks", "An upper bound of a product, for radii",
        form("rmul(a, b)", T, T, result=T,
             note=SAME_BITS + ": the plain product in constant evaluation, whose zero can have the other sign, "
                  "and the step after either zero is $\\eta$"),
    ),
    "add_down_entry": page(
        "blocks", "A sum of two limbs rounded down, on values of the program",
        form("add_down(a, b)", T, T, result=T,
             note=SAME_VALUES + ": computes under rounding to nearest what rounding down gives" + GUARDED),
    ),
    "add_up_entry": page(
        "blocks", "A sum of two limbs rounded up, on values of the program",
        form("add_up(a, b)", T, T, result=T,
             note=SAME_VALUES + ": computes under rounding to nearest what rounding up gives" + GUARDED),
    ),
    "sub_down_entry": page(
        "blocks", "A difference of two limbs rounded down, on values of the program",
        form("sub_down(a, b)", T, T, result=T,
             note=SAME_VALUES + ": computes under rounding to nearest what rounding down gives" + GUARDED),
    ),
    "sub_up_entry": page(
        "blocks", "A difference of two limbs rounded up, on values of the program",
        form("sub_up(a, b)", T, T, result=T,
             note=SAME_VALUES + ": computes under rounding to nearest what rounding up gives" + GUARDED),
    ),
    "mul_down_entry": page(
        "blocks", "A lower bound of a product of two limbs, on values of the program",
        form("mul_down(a, b)", T, T, result=T,
             note="not `constexpr`: its statement is about the fused product, which constant evaluation does not "
                  "have ([Building blocks on T](../developer/design/milestone2.md#building-blocks-on-t)); rounds"
                  + FACTORS),
    ),
    "mul_up_entry": page(
        "blocks", "An upper bound of a product of two limbs, on values of the program",
        form("mul_up(a, b)", T, T, result=T,
             note="not `constexpr`: its statement is about the fused product, which constant evaluation does not "
                  "have ([Building blocks on T](../developer/design/milestone2.md#building-blocks-on-t)); rounds"
                  + FACTORS),
    ),
    # --- Milestone 2, wave 2: the interval kernels (kairn/interval.hpp) --------------------------
    "interval_make_1": page(
        "intervals", "An interval from two limbs",
        form("Interval<T, 1>(lo, hi)", E1, E1, result=I1, note="implicit for one operand; " + EXACT_INTERVAL),
        form("Interval<T, 1>(lo, hi)", T, T, result=I1,
             note="each limb converted to `Expansion<T, 1>` first, exactly; " + EXACT_INTERVAL),
        form("Interval<T, 1>(a)", T, result=I1, note="implicit; $l_o = h_i = a$; " + EXACT_INTERVAL),
        form("Interval<T, 1>(a)", E1, result=I1, note="implicit; $l_o = h_i = a$; " + EXACT_INTERVAL),
        form("from_bounds(lo, hi)", T, T, result=I1, note=FROM_BOUNDS_INTERVAL % "1" + "; " + EXACT_INTERVAL),
        form("from_bounds(lo, hi)", E1, E1, result=I1, note=FROM_BOUNDS_INTERVAL % "1" + "; " + EXACT_INTERVAL),
    ),
    "interval_neg_1": page(
        "intervals", "The negation of an interval, one-limb bounds",
        form("-X", I1, result=I1, note=EXACT_INTERVAL),
    ),
    "interval_add_1": page(
        "intervals", "Sum of intervals, one-limb bounds",
        form("X + Y", I1, I1, result=I1, note=NOT_CONSTEXPR_INTERVAL),
        form("X += Y", I1, I1, result=I1, note=NOT_CONSTEXPR_INTERVAL),
    ),
    "interval_sub_1": page(
        "intervals", "Difference of intervals, one-limb bounds",
        form("X - Y", I1, I1, result=I1, note=NOT_CONSTEXPR_INTERVAL),
        form("X -= Y", I1, I1, result=I1, note=NOT_CONSTEXPR_INTERVAL),
    ),
    "interval_mul_1": page(
        "intervals", "Product of intervals, one-limb bounds",
        form("X * Y", I1, I1, result=I1, note=NOT_CONSTEXPR_INTERVAL),
        form("X *= Y", I1, I1, result=I1, note=NOT_CONSTEXPR_INTERVAL),
    ),
    "interval_add_2": page(
        "intervals", "Sum of intervals, two-limb bounds",
        form("X + Y", I2, I2, result=I2, note=NOT_CONSTEXPR_INTERVAL),
        form("X += Y", I2, I2, result=I2, note=NOT_CONSTEXPR_INTERVAL),
    ),
    "ball_lower_as_1": page(
        "ball", "The lower bound of a ball as a limb, one-limb center",
        form("X.lower_as<T>()", B1, result=T, note=ROUNDS_CONSTEXPR),
        form("X.lower()", B1, result=E1, note="the same value as a one-limb number; " + ROUNDS_CONSTEXPR),
    ),
    "ball_upper_as_1": page(
        "ball", "The upper bound of a ball as a limb, one-limb center",
        form("X.upper_as<T>()", B1, result=T, note=ROUNDS_CONSTEXPR),
        form("X.upper()", B1, result=E1, note="the same value as a one-limb number; " + ROUNDS_CONSTEXPR),
    ),
    "ball_lower_as_2": page(
        "ball", "A lower bound of a ball as a limb, two-limb center",
        form("X.lower_as<T>()", B2, result=T, note=ROUNDS_CONSTEXPR),
    ),
    "ball_upper_as_2": page(
        "ball", "An upper bound of a ball as a limb, two-limb center",
        form("X.upper_as<T>()", B2, result=T, note=ROUNDS_CONSTEXPR),
    ),
    "ball_from_interval_2": page(
        "ball", "A ball with a two-limb center from an interval given as two values of T",
        form("from_interval(lo, hi)", T, T, result=B2,
             note="`Ball<T, 2>::from_interval(lo, hi)`; the bounds are guarded "
                  "([rule R3](../developer/architecture.md#the-kernel-ir)); " + ROUNDS_CONSTEXPR),
        form("from_bounds(lo, hi)", T, T, result=B2, note=FROM_BOUNDS_BALL % "2" + "; " + ROUNDS_CONSTEXPR),
    ),
    "ball_narrow_2_1": page(
        "ball", "A ball with a two-limb center as one with a one-limb center",
        form("Ball<T, 1>(X)", B2, result=B1, note="explicit; " + ROUNDS_CONSTEXPR),
    ),
    # Stage B1: the interval kernels of two limbs, and the set operations, conversions and split of
    # the enclosure interface.
    "interval_neg_2": page(
        "intervals", "The negation of an interval, two-limb bounds",
        form("-X", I2, result=I2, note=EXACT_INTERVAL),
    ),
    "interval_sub_2": page(
        "intervals", "Difference of intervals, two-limb bounds",
        form("X - Y", I2, I2, result=I2, note=NOT_CONSTEXPR_INTERVAL),
        form("X -= Y", I2, I2, result=I2, note=NOT_CONSTEXPR_INTERVAL),
    ),
    "interval_make_2": page(
        "intervals", "An interval from two two-limb numbers that a kernel wrote",
        form("Interval<T, 2>(a)", T, result=I2, note="implicit; $l_o = h_i = a$, " + TO_TWO_LIMBS + ", not guarded "
             "again; " + EXACT_INTERVAL),
        form("from_bounds(lo, hi)", T, T, result=I2,
             note=FROM_BOUNDS_INTERVAL % "2" + "; " + TO_TWO_LIMBS + ", not guarded again; " + EXACT_INTERVAL),
    ),
    "interval_make_2_entry": page(
        "intervals", "An interval from two two-limb numbers that the program gives, each limb guarded",
        form("Interval<T, 2>(lo, hi)", E2, E2, result=I2,
             note="implicit for one operand; " + LIMBS_GUARDED + "; " + EXACT_INTERVAL),
        form("Interval<T, 2>(lo, hi)", T, T, result=I2,
             note=TO_TWO_LIMBS + ", then " + LIMBS_GUARDED + "; " + EXACT_INTERVAL),
        form("Interval<T, 2>(a)", E2, result=I2, note="implicit; $l_o = h_i = a$; " + LIMBS_GUARDED + "; " +
             EXACT_INTERVAL),
        form("from_bounds(lo, hi)", E2, E2, result=I2,
             note=FROM_BOUNDS_INTERVAL % "2" + "; " + LIMBS_GUARDED + "; " + EXACT_INTERVAL),
    ),
    "interval_mul_2": page(
        "intervals", "Product of intervals, two-limb bounds",
        form("X * Y", I2, I2, result=I2,
             note=NOT_CONSTEXPR_INTERVAL + "; the kernel is an ordinary inline function in every setting, which the "
                  "compiler may call rather than inline"),
        form("X *= Y", I2, I2, result=I2, note=NOT_CONSTEXPR_INTERVAL),
    ),
    "interval_hull_1": page(
        "intervals", "The hull of two intervals, one-limb bounds",
        form("X.hull(Y)", I1, I1, result=I1, note=EXACT_INTERVAL),
    ),
    "interval_intersection_1": page(
        "intervals", "The intersection of two intervals, one-limb bounds",
        form("X.intersection(Y)", I1, I1, result=I1, note=EXACT_INTERVAL),
    ),
    "interval_hull_2": page(
        "intervals", "The hull of two intervals, two-limb bounds",
        form("X.hull(Y)", I2, I2, result=I2, note=EXACT_INTERVAL),
    ),
    "interval_intersection_2": page(
        "intervals", "The intersection of two intervals, two-limb bounds",
        form("X.intersection(Y)", I2, I2, result=I2, note=EXACT_INTERVAL),
    ),
    "interval_mid_rad_1": page(
        "intervals", "The midpoint and radius of an interval, one-limb bounds",
        form("X.midpoint()", I1, result=E1, note="$m$; " + MIDRAD_TWICE + "; " + ROUNDS_CONSTEXPR),
        form("X.radius()", I1, result=T, note="$r$; " + MIDRAD_TWICE + "; " + ROUNDS_CONSTEXPR),
        form("X.mid_rad()", I1, result="MidRad<T, 1>", note="$m$ and $r$ from one call; " + ROUNDS_CONSTEXPR),
    ),
    "interval_to_ball_1": page(
        "intervals", "A ball that contains an interval, one-limb bounds",
        form("Ball<T, 1>(X)", I1, result=B1, note="explicit; " + ROUNDS_CONSTEXPR),
    ),
    "interval_split_1": page(
        "intervals", "An interval split at its midpoint, one-limb bounds",
        form("X.split()", I1, result="Split<Interval<T, 1>>",
             note="`left` is $[a_l, a_u]$ and `right` is $[b_l, b_u]$; " + SPLIT_POINT + "; " + ROUNDS_CONSTEXPR),
    ),
    "ball_to_interval_1": page(
        "ball", "The smallest interval that contains a ball, one-limb center",
        form("Interval<T, 1>(X)", B1, result=I1, group="intervals", note="explicit; " + ROUNDS_CONSTEXPR),
    ),
    # Stage B2: the predicates, the three-valued comparisons and the relations of IEEE 1788 of an
    # interval (subset is interval_subset_k), public since the enclosure interface was completed in
    # kairn/interval.hpp and kairn/ball.hpp ([One enclosure interface](enclosure.md)).
    "interval_empty_1": page("intervals", "Whether an interval is empty, one-limb bounds",
                             form("X.is_empty()", I1, result="bool", note=EXACT_INTERVAL)),
    "interval_entire_1": page("intervals", "Whether an interval is the whole line, one-limb bounds",
                              form("X.is_whole()", I1, result="bool", note=WHOLE + "; " + EXACT_INTERVAL)),
    "interval_contains_1": page(
        "intervals", "Whether a point is a member of an interval, one-limb bounds",
        form("X.contains(t)", I1, T, result="bool", note=EXACT_INTERVAL),
        form("X.contains(t)", I1, E1, result="bool", note=EXACT_INTERVAL),
        form("member(t, X)", T, I1, result="Trit", note=MEMBER_EXACT + "; " + EXACT_INTERVAL),
        form("member(t, X)", E1, I1, result="Trit", note=MEMBER_EXACT + "; " + EXACT_INTERVAL)),
    "interval_subset_1": page(
        "intervals", "Whether an interval is a subset of another, one-limb bounds",
        form("Y.contains(X)", I1, I1, result="bool", note="whether $Y \\supseteq X$; " + EXACT_INTERVAL),
        form("ieee1788::subset(X, Y)", I1, I1, result="bool", note="the relation subset of IEEE 1788; " + EXACT_INTERVAL)),
    "interval_positive_1": page("intervals", "Whether every member of an interval is positive, one-limb bounds",
                                form("X.certainly_positive()", I1, result="bool", note=EXACT_INTERVAL)),
    "interval_negative_1": page("intervals", "Whether every member of an interval is negative, one-limb bounds",
                                form("X.certainly_negative()", I1, result="bool", note=EXACT_INTERVAL)),
    "interval_zero_1": page("intervals", "Whether an interval is [0, 0], one-limb bounds",
                            form("X.certainly_zero()", I1, result="bool", note=EXACT_INTERVAL)),
    "interval_less_1": page(
        "intervals", "The three-valued X < Y of intervals, one-limb bounds",
        form("less(X, Y)", I1, I1, result="Trit", note=EXACT_INTERVAL),
        form("greater(Y, X)", I1, I1, result="Trit", note="the operands exchanged; " + EXACT_INTERVAL)),
    "interval_less_equal_1": page(
        "intervals", "The three-valued X <= Y of intervals, one-limb bounds",
        form("less_equal(X, Y)", I1, I1, result="Trit", note=EXACT_INTERVAL),
        form("greater_equal(Y, X)", I1, I1, result="Trit", note="the operands exchanged; " + EXACT_INTERVAL)),
    "interval_equal_1": page(
        "intervals", "The three-valued X = Y of intervals, one-limb bounds",
        form("equal(X, Y)", I1, I1, result="Trit", note=EXACT_INTERVAL),
        form("not_equal(X, Y)", I1, I1, result="Trit", note=OPPOSITE + "; " + EXACT_INTERVAL)),
    "interval_rel_equal_1": page("intervals", "The relation equal of IEEE 1788, one-limb bounds",
                                 form("ieee1788::equal(X, Y)", I1, I1, result="bool", note=EXACT_INTERVAL)),
    "interval_rel_interior_1": page("intervals", "The relation interior of IEEE 1788, one-limb bounds",
                                    form("ieee1788::interior(X, Y)", I1, I1, result="bool", note=EXACT_INTERVAL)),
    "interval_rel_disjoint_1": page("intervals", "The relation disjoint of IEEE 1788, one-limb bounds",
                                    form("ieee1788::disjoint(X, Y)", I1, I1, result="bool", note=EXACT_INTERVAL)),
    "interval_empty_2": page("intervals", "Whether an interval is empty, two-limb bounds",
                             form("X.is_empty()", I2, result="bool", note=EXACT_INTERVAL)),
    "interval_entire_2": page("intervals", "Whether an interval is the whole line, two-limb bounds",
                              form("X.is_whole()", I2, result="bool", note=WHOLE + "; " + EXACT_INTERVAL)),
    "interval_contains_2": page(
        "intervals", "Whether a point is a member of an interval, two-limb bounds",
        form("X.contains(t)", I2, E2, result="bool", note=EXACT_INTERVAL),
        form("X.contains(t)", I2, T, result="bool", note=POINT_TWO + "; " + EXACT_INTERVAL),
        form("member(t, X)", E2, I2, result="Trit", note=MEMBER_EXACT + "; " + EXACT_INTERVAL),
        form("member(t, X)", T, I2, result="Trit", note=MEMBER_EXACT + "; " + POINT_TWO + "; " + EXACT_INTERVAL)),
    "interval_subset_2": page(
        "intervals", "Whether an interval is a subset of another, two-limb bounds",
        form("Y.contains(X)", I2, I2, result="bool", note="whether $Y \\supseteq X$; " + EXACT_INTERVAL),
        form("ieee1788::subset(X, Y)", I2, I2, result="bool", note="the relation subset of IEEE 1788; " + EXACT_INTERVAL)),
    "interval_positive_2": page("intervals", "Whether every member of an interval is positive, two-limb bounds",
                                form("X.certainly_positive()", I2, result="bool", note=EXACT_INTERVAL)),
    "interval_negative_2": page("intervals", "Whether every member of an interval is negative, two-limb bounds",
                                form("X.certainly_negative()", I2, result="bool", note=EXACT_INTERVAL)),
    "interval_zero_2": page("intervals", "Whether an interval is [0, 0], two-limb bounds",
                            form("X.certainly_zero()", I2, result="bool", note=EXACT_INTERVAL)),
    "interval_less_2": page(
        "intervals", "The three-valued X < Y of intervals, two-limb bounds",
        form("less(X, Y)", I2, I2, result="Trit", note=EXACT_INTERVAL),
        form("greater(Y, X)", I2, I2, result="Trit", note="the operands exchanged; " + EXACT_INTERVAL)),
    "interval_less_equal_2": page(
        "intervals", "The three-valued X <= Y of intervals, two-limb bounds",
        form("less_equal(X, Y)", I2, I2, result="Trit", note=EXACT_INTERVAL),
        form("greater_equal(Y, X)", I2, I2, result="Trit", note="the operands exchanged; " + EXACT_INTERVAL)),
    "interval_equal_2": page(
        "intervals", "The three-valued X = Y of intervals, two-limb bounds",
        form("equal(X, Y)", I2, I2, result="Trit", note=EXACT_INTERVAL),
        form("not_equal(X, Y)", I2, I2, result="Trit", note=OPPOSITE + "; " + EXACT_INTERVAL)),
    "interval_rel_equal_2": page("intervals", "The relation equal of IEEE 1788, two-limb bounds",
                                 form("ieee1788::equal(X, Y)", I2, I2, result="bool", note=EXACT_INTERVAL)),
    "interval_rel_interior_2": page("intervals", "The relation interior of IEEE 1788, two-limb bounds",
                                    form("ieee1788::interior(X, Y)", I2, I2, result="bool", note=EXACT_INTERVAL)),
    "interval_rel_disjoint_2": page("intervals", "The relation disjoint of IEEE 1788, two-limb bounds",
                                    form("ieee1788::disjoint(X, Y)", I2, I2, result="bool", note=EXACT_INTERVAL)),
    # Stage S1: the functions of a set (abs, min, max, the roundings to an integer, sqr, and the
    # cancellative difference and sum of one limb), the relations less, strictLess, precedes and
    # strictPrecedes of IEEE 1788, and the tests and numbers of one interval (is_singleton,
    # is_common, is_finite, width, magnitude, mignitude): each under its name in kairn and the
    # standard's in kairn::ieee1788, which forwards to it. Each form takes kairn::unverified on an
    # operand while its kernel is unverified.
    "interval_abs_1": page(
        "intervals", "The absolute value of an interval, one-limb bounds",
        form("abs(X)", I1, result=I1, note="$[\\mathrm{mig}(X), \\mathrm{mag}(X)]$; " + EXACT_INTERVAL),
        form("ieee1788::abs(X)", I1, result=I1, note="the standard's name of `abs(X)`; " + EXACT_INTERVAL),
        form("abs(X)", B1, result=B1, note="$\\{\\lvert x\\rvert : x \\in X\\}$; " + ball_through(1, select=True))),
    "interval_abs_2": page(
        "intervals", "The absolute value of an interval, two-limb bounds",
        form("abs(X)", I2, result=I2, note="$[\\mathrm{mig}(X), \\mathrm{mag}(X)]$; " + EXACT_INTERVAL),
        form("ieee1788::abs(X)", I2, result=I2, note="the standard's name of `abs(X)`; " + EXACT_INTERVAL),
        form("abs(X)", B2, result=B2, note="$\\{\\lvert x\\rvert : x \\in X\\}$; " + ball_through(2, select=True))),
    "interval_min_1": page(
        "intervals", "The minimum of two intervals, one-limb bounds",
        form("min(X, Y)", I1, I1, result=I1, note="written `(kairn::min)(X, Y)` where a macro `min` may be "
             "defined; " + EXACT_INTERVAL),
        form("ieee1788::min(X, Y)", I1, I1, result=I1, note="the standard's name of `min(X, Y)`; " + EXACT_INTERVAL),
        form("min(X, Y)", B1, B1, result=B1, note="$\\{\\min(x, y)\\}$, written `(kairn::min)(X, Y)` where a macro `min` may be defined; " + ball_through(1, select=True))),
    "interval_min_2": page(
        "intervals", "The minimum of two intervals, two-limb bounds",
        form("min(X, Y)", I2, I2, result=I2, note="written `(kairn::min)(X, Y)` where a macro `min` may be "
             "defined; " + EXACT_INTERVAL),
        form("ieee1788::min(X, Y)", I2, I2, result=I2, note="the standard's name of `min(X, Y)`; " + EXACT_INTERVAL),
        form("min(X, Y)", B2, B2, result=B2, note="$\\{\\min(x, y)\\}$, written `(kairn::min)(X, Y)` where a macro `min` may be defined; " + ball_through(2, select=True))),
    "interval_max_1": page(
        "intervals", "The maximum of two intervals, one-limb bounds",
        form("max(X, Y)", I1, I1, result=I1, note="written `(kairn::max)(X, Y)` where a macro `max` may be "
             "defined; " + EXACT_INTERVAL),
        form("ieee1788::max(X, Y)", I1, I1, result=I1, note="the standard's name of `max(X, Y)`; " + EXACT_INTERVAL),
        form("max(X, Y)", B1, B1, result=B1, note="$\\{\\max(x, y)\\}$, written `(kairn::max)(X, Y)` where a macro `max` may be defined; " + ball_through(1, select=True))),
    "interval_max_2": page(
        "intervals", "The maximum of two intervals, two-limb bounds",
        form("max(X, Y)", I2, I2, result=I2, note="written `(kairn::max)(X, Y)` where a macro `max` may be "
             "defined; " + EXACT_INTERVAL),
        form("ieee1788::max(X, Y)", I2, I2, result=I2, note="the standard's name of `max(X, Y)`; " + EXACT_INTERVAL),
        form("max(X, Y)", B2, B2, result=B2, note="$\\{\\max(x, y)\\}$, written `(kairn::max)(X, Y)` where a macro `max` may be defined; " + ball_through(2, select=True))),
    "interval_floor_1": page(
        "intervals", "An interval rounded down to integers (floor), one-limb bounds",
        form("floor(X)", I1, result=I1, note="$[\\lfloor l \\rfloor, \\lfloor h \\rfloor]$; " + ROUNDS_CONSTEXPR),
        form("ieee1788::floor(X)", I1, result=I1, note="the standard's name of `floor(X)`; " + ROUNDS_CONSTEXPR),
        form("floor(X)", B1, result=B1, note="the hull of $\\{\\lfloor x \\rfloor\\}$; " + ball_through(1))),
    "interval_floor_2": page(
        "intervals", "An interval rounded down to integers (floor), two-limb bounds",
        form("floor(X)", I2, result=I2, note="$[\\lfloor l \\rfloor, \\lfloor h \\rfloor]$; " + ROUNDS_CONSTEXPR),
        form("ieee1788::floor(X)", I2, result=I2, note="the standard's name of `floor(X)`; " + ROUNDS_CONSTEXPR),
        form("floor(X)", B2, result=B2, note="the hull of $\\{\\lfloor x \\rfloor\\}$; " + ball_through(2))),
    "interval_ceil_1": page(
        "intervals", "An interval rounded up to integers (ceil), one-limb bounds",
        form("ceil(X)", I1, result=I1, note="$[\\lceil l \\rceil, \\lceil h \\rceil]$; " + ROUNDS_CONSTEXPR),
        form("ieee1788::ceil(X)", I1, result=I1, note="the standard's name of `ceil(X)`; " + ROUNDS_CONSTEXPR),
        form("ceil(X)", B1, result=B1, note="the hull of $\\{\\lceil x \\rceil\\}$; " + ball_through(1))),
    "interval_ceil_2": page(
        "intervals", "An interval rounded up to integers (ceil), two-limb bounds",
        form("ceil(X)", I2, result=I2, note="$[\\lceil l \\rceil, \\lceil h \\rceil]$; " + ROUNDS_CONSTEXPR),
        form("ieee1788::ceil(X)", I2, result=I2, note="the standard's name of `ceil(X)`; " + ROUNDS_CONSTEXPR),
        form("ceil(X)", B2, result=B2, note="the hull of $\\{\\lceil x \\rceil\\}$; " + ball_through(2))),
    "interval_trunc_1": page(
        "intervals", "An interval rounded toward zero to integers (trunc), one-limb bounds",
        form("trunc(X)", I1, result=I1, note="the bounds rounded toward zero; " + ROUNDS_CONSTEXPR),
        form("ieee1788::trunc(X)", I1, result=I1, note="the standard's name of `trunc(X)`; " + ROUNDS_CONSTEXPR),
        form("trunc(X)", B1, result=B1, note="the hull of the truncations; " + ball_through(1))),
    "interval_trunc_2": page(
        "intervals", "An interval rounded toward zero to integers (trunc), two-limb bounds",
        form("trunc(X)", I2, result=I2, note="the bounds rounded toward zero; " + ROUNDS_CONSTEXPR),
        form("ieee1788::trunc(X)", I2, result=I2, note="the standard's name of `trunc(X)`; " + ROUNDS_CONSTEXPR),
        form("trunc(X)", B2, result=B2, note="the hull of the truncations; " + ball_through(2))),
    "interval_round_even_1": page(
        "intervals", "An interval rounded to the nearest integers, ties to even, one-limb bounds",
        form("roundeven(X)", I1, result=I1, note="as C23 `roundeven` on each bound; " + ROUNDS_CONSTEXPR),
        form("ieee1788::roundTiesToEven(X)", I1, result=I1, note="the standard's name of `roundeven(X)`; " +
             ROUNDS_CONSTEXPR),
        form("roundeven(X)", B1, result=B1, note="the hull of the roundings ties to even; " + ball_through(1))),
    "interval_round_even_2": page(
        "intervals", "An interval rounded to the nearest integers, ties to even, two-limb bounds",
        form("roundeven(X)", I2, result=I2, note="as C23 `roundeven` on each bound; " + ROUNDS_CONSTEXPR),
        form("ieee1788::roundTiesToEven(X)", I2, result=I2, note="the standard's name of `roundeven(X)`; " +
             ROUNDS_CONSTEXPR),
        form("roundeven(X)", B2, result=B2, note="the hull of the roundings ties to even; " + ball_through(2))),
    "interval_round_away_1": page(
        "intervals", "An interval rounded to the nearest integers, ties away from zero, one-limb bounds",
        form("round(X)", I1, result=I1, note="as `std::round` on each bound; " + ROUNDS_CONSTEXPR),
        form("ieee1788::roundTiesToAway(X)", I1, result=I1, note="the standard's name of `round(X)`; " +
             ROUNDS_CONSTEXPR),
        form("round(X)", B1, result=B1, note="the hull of the roundings ties away from zero; " + ball_through(1))),
    "interval_round_away_2": page(
        "intervals", "An interval rounded to the nearest integers, ties away from zero, two-limb bounds",
        form("round(X)", I2, result=I2, note="as `std::round` on each bound; " + ROUNDS_CONSTEXPR),
        form("ieee1788::roundTiesToAway(X)", I2, result=I2, note="the standard's name of `round(X)`; " +
             ROUNDS_CONSTEXPR),
        form("round(X)", B2, result=B2, note="the hull of the roundings ties away from zero; " + ball_through(2))),
    "interval_sqr_1": page(
        "intervals", "The square of an interval, one-limb bounds",
        form("sqr(X)", I1, result=I1, note="$\\{x^2 : x \\in X\\}$, tighter than `X * X` when $X$ contains 0; " +
             NOT_CONSTEXPR_INTERVAL),
        form("ieee1788::sqr(X)", I1, result=I1, note="the standard's name of `sqr(X)`; " + NOT_CONSTEXPR_INTERVAL),
        form("sqr(X)", B1, result=B1, note="$\\{x^2 : x \\in X\\}$, tighter than `X * X` when $X$ contains 0; " + ball_through(1, constexpr=False))),
    # Stage S3: the division and the square root of one limb.
    "interval_div_1": page(
        "intervals", "Quotient of intervals, one-limb bounds",
        form("X / Y", I1, I1, result=I1, note="$\\{x / y : x \\in X, y \\in Y, y \\ne 0\\}$ (IEEE 1788); " +
             NOT_CONSTEXPR_INTERVAL),
        form("X / a", I1, T, result=I1, note="`X / Interval(a)`; " + NOT_CONSTEXPR_INTERVAL),
        form("a / Y", T, I1, result=I1, note="`Interval(a) / Y`; " + NOT_CONSTEXPR_INTERVAL),
        form("X /= Y", I1, I1, result=I1, note=NOT_CONSTEXPR_INTERVAL),
        form("X /= a", I1, T, result=I1, note=NOT_CONSTEXPR_INTERVAL),
        form("recip(Y)", I1, result=I1, note="`Interval(1) / Y`; " + NOT_CONSTEXPR_INTERVAL),
        form("ieee1788::recip(Y)", I1, result=I1, note="the standard's name of `recip(Y)`; " +
             NOT_CONSTEXPR_INTERVAL),
        form("mul_rev_to_pair(B, C)", I1, I1, result="IntervalPair<T, 1>",
             note="$\\{x : x b = c, b \\in B, c \\in C\\}$ as two intervals (IEEE 1788, mulRevToPair), each a "
             "quotient by this kernel; the union contains the set by an argument from its statements, not one "
             "statement; " + NOT_CONSTEXPR_INTERVAL),
        form("ieee1788::mulRevToPair(B, C)", I1, I1, result="IntervalPair<T, 1>",
             note="the standard's name of `mul_rev_to_pair(B, C)`; " + NOT_CONSTEXPR_INTERVAL),
        form("X / Y", B1, B1, result=B1, note=ball_through(1, constexpr=False)),
        form("X /= Y", B1, B1, result=B1, note=ball_through(1, constexpr=False)),
        form("recip(Y)", B1, result=B1, note="`Ball(1) / Y`; " + ball_through(1, constexpr=False)),
        form("X / Y", U, U, result=U, note=UPWARD_THROUGH_DEFAULT % (
            "quotient", "div", "also `X / t`, `t / X`, `X /= Y`, `X /= t` and `recip(Y)`, with `Interval(t)` and "
            "`Interval(1)`; "))),
    "interval_sqrt_1": page(
        "intervals", "The square root of an interval, one-limb bounds",
        form("sqrt(X)", I1, result=I1, note="$\\{\\sqrt{x} : x \\in X, x \\ge 0\\}$ (IEEE 1788); " +
             NOT_CONSTEXPR_INTERVAL),
        form("ieee1788::sqrt(X)", I1, result=I1, note="the standard's name of `sqrt(X)`; " + NOT_CONSTEXPR_INTERVAL),
        form("sqrt(X)", B1, result=B1, note="$\\{\\sqrt{x} : x \\in X, x \\ge 0\\}$; " +
             ball_through(1, constexpr=False)),
        form("sqrt(X)", U, result=U, note=UPWARD_THROUGH_DEFAULT % ("root", "sqrt", ""))),
    # Stage S3: the division and the square root of two limbs, each bound moved outward by the proved
    # bound of its error (the owner's decision of 2026-12-17, "Widen by the proved bound").
    "interval_div_2": page(
        "intervals", "Quotient of intervals, two-limb bounds",
        form("X / Y", I2, I2, result=I2, note="$\\{x / y : x \\in X, y \\in Y, y \\ne 0\\}$ (IEEE 1788); each bound "
             "the quotient of two limbs moved outward by the proved bound of its error; " + NOT_CONSTEXPR_INTERVAL +
             "; the kernel is an ordinary inline function in every setting, which the compiler may call rather than "
             "inline"),
        form("X / a", I2, T, result=I2, note="`X / Interval(a)`; " + NOT_CONSTEXPR_INTERVAL),
        form("a / Y", T, I2, result=I2, note="`Interval(a) / Y`; " + NOT_CONSTEXPR_INTERVAL),
        form("X /= Y", I2, I2, result=I2, note=NOT_CONSTEXPR_INTERVAL),
        form("X /= a", I2, T, result=I2, note=NOT_CONSTEXPR_INTERVAL),
        form("recip(Y)", I2, result=I2, note="`Interval(1) / Y`; " + NOT_CONSTEXPR_INTERVAL),
        form("ieee1788::recip(Y)", I2, result=I2, note="the standard's name of `recip(Y)`; " +
             NOT_CONSTEXPR_INTERVAL),
        form("mul_rev_to_pair(B, C)", I2, I2, result="IntervalPair<T, 2>",
             note="$\\{x : x b = c, b \\in B, c \\in C\\}$ as two intervals (IEEE 1788, mulRevToPair), each a "
             "quotient by this kernel; the union contains the set by an argument from its statements, not one "
             "statement; " + NOT_CONSTEXPR_INTERVAL),
        form("ieee1788::mulRevToPair(B, C)", I2, I2, result="IntervalPair<T, 2>",
             note="the standard's name of `mul_rev_to_pair(B, C)`; " + NOT_CONSTEXPR_INTERVAL)),
    "interval_sqrt_2": page(
        "intervals", "The square root of an interval, two-limb bounds",
        form("sqrt(X)", I2, result=I2, note="$\\{\\sqrt{x} : x \\in X, x \\ge 0\\}$ (IEEE 1788); each bound the "
             "root of two limbs moved outward by the proved bound of its error; " + NOT_CONSTEXPR_INTERVAL),
        form("ieee1788::sqrt(X)", I2, result=I2, note="the standard's name of `sqrt(X)`; " +
             NOT_CONSTEXPR_INTERVAL)),
    "interval_sqr_2": page(
        "intervals", "The square of an interval, two-limb bounds",
        form("sqr(X)", I2, result=I2, note="$\\{x^2 : x \\in X\\}$, tighter than `X * X` when $X$ contains 0; " +
             NOT_CONSTEXPR_INTERVAL),
        form("ieee1788::sqr(X)", I2, result=I2, note="the standard's name of `sqr(X)`; " + NOT_CONSTEXPR_INTERVAL),
        form("sqr(X)", B2, result=B2, note="$\\{x^2 : x \\in X\\}$, tighter than `X * X` when $X$ contains 0; " + ball_through(2, constexpr=False))),
    "interval_width_1": page(
        "intervals", "The width of an interval, one-limb bounds",
        form("X.width()", I1, result=T, note="$\\mathrm{RU}(h - l)$; a NaN for the empty set; " + ROUNDS_CONSTEXPR),
        form("ieee1788::wid(X)", I1, result=T, note="the standard's name of `X.width()`; " + ROUNDS_CONSTEXPR)),
    "interval_width_2": page(
        "intervals", "The width of an interval, two-limb bounds",
        form("X.width()", I2, result=T, note="a number of `T` not below $h - l$; a NaN for the empty set; rounds, "
             "and is preceded by the debug build's check of the rounding mode; not usable in constant evaluation: "
             "its kernel has fused operations"),
        form("ieee1788::wid(X)", I2, result=T, note="the standard's name of `X.width()`; rounds; not usable in "
             "constant evaluation")),
    "interval_magnitude_1": page(
        "intervals", "The magnitude of an interval, one-limb bounds",
        form("X.magnitude()", I1, result=E1, note="$\\max(|l|, |h|)$; a NaN for the empty set; " + EXACT_INTERVAL),
        form("ieee1788::mag(X)", I1, result=E1, note="the standard's name of `X.magnitude()`; " + EXACT_INTERVAL)),
    "interval_magnitude_2": page(
        "intervals", "The magnitude of an interval, two-limb bounds",
        form("X.magnitude()", I2, result=E2, note="$\\max(|l|, |h|)$; a NaN for the empty set; " + EXACT_INTERVAL),
        form("ieee1788::mag(X)", I2, result=E2, note="the standard's name of `X.magnitude()`; " + EXACT_INTERVAL)),
    "interval_mignitude_1": page(
        "intervals", "The mignitude of an interval, one-limb bounds",
        form("X.mignitude()", I1, result=E1, note="0 when $X$ contains 0, otherwise $\\min(|l|, |h|)$; a NaN for the "
             "empty set; " + EXACT_INTERVAL),
        form("ieee1788::mig(X)", I1, result=E1, note="the standard's name of `X.mignitude()`; " + EXACT_INTERVAL)),
    "interval_mignitude_2": page(
        "intervals", "The mignitude of an interval, two-limb bounds",
        form("X.mignitude()", I2, result=E2, note="0 when $X$ contains 0, otherwise $\\min(|l|, |h|)$; a NaN for the "
             "empty set; " + EXACT_INTERVAL),
        form("ieee1788::mig(X)", I2, result=E2, note="the standard's name of `X.mignitude()`; " + EXACT_INTERVAL)),
    "interval_singleton_1": page(
        "intervals", "Whether an interval has exactly one member, one-limb bounds",
        form("X.is_singleton()", I1, result="bool", note=EXACT_INTERVAL),
        form("ieee1788::isSingleton(X)", I1, result="bool", note="the standard's name; " + EXACT_INTERVAL)),
    "interval_singleton_2": page(
        "intervals", "Whether an interval has exactly one member, two-limb bounds",
        form("X.is_singleton()", I2, result="bool", note=EXACT_INTERVAL),
        form("ieee1788::isSingleton(X)", I2, result="bool", note="the standard's name; " + EXACT_INTERVAL)),
    "interval_common_1": page(
        "intervals", "Whether an interval is nonempty and bounded, one-limb bounds",
        form("X.is_common()", I1, result="bool", note="a common interval of IEEE 1788; " + EXACT_INTERVAL),
        form("X.is_finite()", I1, result="bool", note="the same question, the meaning of a ball's `is_finite()`; " +
             EXACT_INTERVAL),
        form("ieee1788::isCommonInterval(X)", I1, result="bool", note="the standard's name; " + EXACT_INTERVAL)),
    "interval_common_2": page(
        "intervals", "Whether an interval is nonempty and bounded, two-limb bounds",
        form("X.is_common()", I2, result="bool", note="a common interval of IEEE 1788; " + EXACT_INTERVAL),
        form("X.is_finite()", I2, result="bool", note="the same question, the meaning of a ball's `is_finite()`; " +
             EXACT_INTERVAL),
        form("ieee1788::isCommonInterval(X)", I2, result="bool", note="the standard's name; " + EXACT_INTERVAL)),
    "interval_rel_less_1": page("intervals", "The relation less of IEEE 1788, one-limb bounds",
                                form("ieee1788::less(X, Y)", I1, I1, result="bool", note=EXACT_INTERVAL)),
    "interval_rel_less_2": page("intervals", "The relation less of IEEE 1788, two-limb bounds",
                                form("ieee1788::less(X, Y)", I2, I2, result="bool", note=EXACT_INTERVAL)),
    "interval_rel_strict_less_1": page("intervals", "The relation strictLess of IEEE 1788, one-limb bounds",
                                       form("ieee1788::strictLess(X, Y)", I1, I1, result="bool", note=EXACT_INTERVAL)),
    "interval_rel_strict_less_2": page("intervals", "The relation strictLess of IEEE 1788, two-limb bounds",
                                       form("ieee1788::strictLess(X, Y)", I2, I2, result="bool", note=EXACT_INTERVAL)),
    "interval_rel_precedes_1": page("intervals", "The relation precedes of IEEE 1788, one-limb bounds",
                                    form("ieee1788::precedes(X, Y)", I1, I1, result="bool", note=EXACT_INTERVAL)),
    "interval_rel_precedes_2": page("intervals", "The relation precedes of IEEE 1788, two-limb bounds",
                                    form("ieee1788::precedes(X, Y)", I2, I2, result="bool", note=EXACT_INTERVAL)),
    "interval_rel_strict_precedes_1": page(
        "intervals", "The relation strictPrecedes of IEEE 1788, one-limb bounds",
        form("ieee1788::strictPrecedes(X, Y)", I1, I1, result="bool", note=EXACT_INTERVAL)),
    "interval_rel_strict_precedes_2": page(
        "intervals", "The relation strictPrecedes of IEEE 1788, two-limb bounds",
        form("ieee1788::strictPrecedes(X, Y)", I2, I2, result="bool", note=EXACT_INTERVAL)),
    "interval_cancel_minus_1": page(
        "intervals", "The cancellative difference of two intervals, one-limb bounds",
        form("cancel_minus(X, Y)", I1, I1, result=I1, note="the inner difference: the $t$ with $t + Y \\subseteq X$; "
             + ROUNDS_CONSTEXPR),
        form("cancel_plus(X, Y)", I1, I1, result=I1, note="`cancel_minus(X, -Y)`, the negation exact "
             "([`interval_neg_1`](interval_neg_1.md)): a composition of two proved kernels, not one statement; " +
             ROUNDS_CONSTEXPR),
        form("ieee1788::cancelMinus(X, Y)", I1, I1, result=I1, note="the standard's name of `cancel_minus(X, Y)`; " +
             ROUNDS_CONSTEXPR),
        form("ieee1788::cancelPlus(X, Y)", I1, I1, result=I1, note="the standard's name of `cancel_plus(X, Y)`; " +
             ROUNDS_CONSTEXPR),
        note="There is none of two limbs: deciding exactly whether $\\mathrm{wid}(Y) \\le \\mathrm{wid}(X)$ "
             "takes the sign of a sum of eight numbers of `T`, for which no proved kernel exists."),
    # The conversions of two limbs, the ball from an interval of one limb, and the hull and the
    # intersection of balls of two limbs.
    "interval_mid_rad_2": page(
        "intervals", "The midpoint and radius of an interval, two-limb bounds",
        form("X.midpoint()", I2, result=E2, note="$m$; " + MIDRAD_TWICE + "; " + ROUNDS),
        form("X.radius()", I2, result=T, note="$r$; " + MIDRAD_TWICE + "; " + ROUNDS),
        form("X.mid_rad()", I2, result="MidRad<T, 2>", note="$m$ and $r$ from one call; " + ROUNDS)),
    "interval_to_ball_2": page("intervals", "A ball that contains an interval, two-limb bounds",
                               form("Ball<T, 2>(X)", I2, result=B2, note="explicit; " + ROUNDS)),
    "interval_split_2": page(
        "intervals", "An interval split at its midpoint, two-limb bounds",
        form("X.split()", I2, result="Split<Interval<T, 2>>",
             note="`left` is $[a_l, a_u]$ and `right` is $[b_l, b_u]$; " + SPLIT_POINT + "; " + ROUNDS_CONSTEXPR)),
    "ball_to_interval_2": page(
        "ball", "An interval that contains a ball, two-limb center",
        form("Interval<T, 2>(X)", B2, result=I2, group="intervals", note="explicit; " + ROUNDS),
        form("X.lower()", B2, result=E2, note="$z_l$; the kernel computes both bounds; " + ROUNDS),
        form("X.upper()", B2, result=E2, note="$z_u$; the kernel computes both bounds; " + ROUNDS)),
    "ball_from_interval_1": page(
        "ball", "A ball with a one-limb center from an interval given as two values of T",
        form("from_interval(lo, hi)", T, T, result=B1,
             note="`Ball<T, 1>::from_interval(lo, hi)`, the ball of `Interval<T, 1>(lo, hi)` in one kernel; the "
                  "bounds are guarded ([rule R3](../developer/architecture.md#the-kernel-ir)); " + ROUNDS_CONSTEXPR),
        form("from_bounds(lo, hi)", T, T, result=B1, note=FROM_BOUNDS_BALL % "1" + "; " + ROUNDS_CONSTEXPR),
        form("from_bounds(lo, hi)", E1, E1, result=B1, note=FROM_BOUNDS_BALL % "1" + "; " + ROUNDS_CONSTEXPR)),
    "ball_hull_2": page("ball", "A ball that contains two balls, two-limb center",
                        form("X.hull(Y)", B2, B2, result=B2, note=HULL_NOTE + "; " + ROUNDS)),
    "ball_intersection_2": page("ball", "A ball that contains the intersection of two balls, two-limb center",
                                form("X.intersection(Y)", B2, B2, result=B2, note=INTERSECTION_NOTE + "; " + ROUNDS)),
    # The set operations of a ball.
    "ball_hull_1": page("ball", "A ball that contains two balls, one-limb center",
                        form("X.hull(Y)", B1, B1, result=B1, note=HULL_NOTE + "; " + ROUNDS_CONSTEXPR)),
    "ball_intersection_1": page("ball", "A ball that contains the intersection of two balls, one-limb center",
                                form("X.intersection(Y)", B1, B1, result=B1, note=INTERSECTION_NOTE + "; " + ROUNDS_CONSTEXPR)),
    "ball_split_1": page("ball", "Two balls that cover a ball, one-limb center",
                         form("X.split()", B1, result="Split<Ball<T, 1>>", note=BALL_SPLIT + "; " + ROUNDS)),
    "ball_split_2": page("ball", "Two balls that cover a ball, two-limb center",
                         form("X.split()", B2, result="Split<Ball<T, 2>>", note=BALL_SPLIT + "; " + ROUNDS)),
    # The predicates and the three-valued comparisons of a ball.
    "ball_contains_point_1": page(
        "ball", "Whether a point is a member of a ball, one-limb center",
        form("X.contains(t)", B1, T, result="bool", note=ROUNDS_CONSTEXPR),
        form("X.contains(t)", B1, E1, result="bool", note=ROUNDS_CONSTEXPR),
        form("member(t, X)", T, B1, result="Trit", note=MEMBER_EXACT + "; " + ROUNDS_CONSTEXPR),
        form("member(t, X)", E1, B1, result="Trit", note=MEMBER_EXACT + "; " + ROUNDS_CONSTEXPR)),
    "ball_contains_ball_1": page("ball", "Whether a ball contains another, one-limb center",
                                 form("X.contains(Y)", B1, B1, result="bool",
                                      note="whether $X \\supseteq Y$; " + ROUNDS_CONSTEXPR)),
    "ball_positive_1": page("ball", "Whether every member of a ball is positive, one-limb center",
                            form("X.certainly_positive()", B1, result="bool", note=EXACT_INTERVAL)),
    "ball_negative_1": page("ball", "Whether every member of a ball is negative, one-limb center",
                            form("X.certainly_negative()", B1, result="bool", note=EXACT_INTERVAL)),
    "ball_zero_1": page("ball", "Whether a ball is the point 0, one-limb center",
                        form("X.certainly_zero()", B1, result="bool", note=EXACT_INTERVAL)),
    "ball_less_1": page(
        "ball", "The three-valued X < Y of balls, one-limb center",
        form("less(X, Y)", B1, B1, result="Trit", note=ROUNDS_CONSTEXPR),
        form("greater(Y, X)", B1, B1, result="Trit", note="the operands exchanged; " + ROUNDS_CONSTEXPR)),
    "ball_less_equal_1": page(
        "ball", "The three-valued X <= Y of balls, one-limb center",
        form("less_equal(X, Y)", B1, B1, result="Trit", note=ROUNDS_CONSTEXPR),
        form("greater_equal(Y, X)", B1, B1, result="Trit", note="the operands exchanged; " + ROUNDS_CONSTEXPR)),
    "ball_equal_1": page(
        "ball", "The three-valued X = Y of balls, one-limb center",
        form("equal(X, Y)", B1, B1, result="Trit", note=ROUNDS_CONSTEXPR),
        form("not_equal(X, Y)", B1, B1, result="Trit", note=OPPOSITE + "; " + ROUNDS_CONSTEXPR)),
    "ball_contains_point_2": page(
        "ball", "Whether a point is a member of a ball, two-limb center",
        form("member(t, X)", E2, B2, result="Trit", note="yes, no or unknown; " + ROUNDS),
        form("member(t, X)", T, B2, result="Trit", note="yes, no or unknown; " + POINT_TWO + "; " + ROUNDS),
        form("X.contains(t)", B2, E2, result="bool", note="$\\mathit{yes}$; " + ROUNDS),
        form("X.contains(t)", B2, T, result="bool", note="$\\mathit{yes}$; " + POINT_TWO + "; " + ROUNDS)),
    "ball_contains_ball_2": page("ball", "Whether a ball contains another, two-limb center",
                                 form("X.contains(Y)", B2, B2, result="bool", note="whether $X \\supseteq Y$; " + ROUNDS)),
    "ball_positive_2": page("ball", "Whether every member of a ball is positive, two-limb center",
                            form("X.certainly_positive()", B2, result="bool", note=EXACT_INTERVAL)),
    "ball_negative_2": page("ball", "Whether every member of a ball is negative, two-limb center",
                            form("X.certainly_negative()", B2, result="bool", note=EXACT_INTERVAL)),
    "ball_zero_2": page("ball", "Whether a ball is the point 0, two-limb center",
                        form("X.certainly_zero()", B2, result="bool", note=EXACT_INTERVAL)),
    "ball_less_2": page(
        "ball", "The three-valued X < Y of balls, two-limb center",
        form("less(X, Y)", B2, B2, result="Trit", note=ROUNDS),
        form("greater(Y, X)", B2, B2, result="Trit", note="the operands exchanged; " + ROUNDS)),
    "ball_less_equal_2": page(
        "ball", "The three-valued X <= Y of balls, two-limb center",
        form("less_equal(X, Y)", B2, B2, result="Trit", note=ROUNDS),
        form("greater_equal(Y, X)", B2, B2, result="Trit", note="the operands exchanged; " + ROUNDS)),
    "ball_equal_2": page(
        "ball", "The three-valued X = Y of balls, two-limb center",
        form("equal(X, Y)", B2, B2, result="Trit", note=ROUNDS),
        form("not_equal(X, Y)", B2, B2, result="Trit", note=OPPOSITE + "; " + ROUNDS)),
    # The building blocks of the intervals: parts of the interval kernels.
    "mul_dir_1": page("building-blocks", "Both directed products of two limbs, a zero factor giving zero"),
    "add_ball_2_2": page("building-blocks", "A sum of two-limb numbers with a bound of its error"),
    "mul_ball_2_2": page("building-blocks", "A product of two-limb numbers with a bound of its error"),
    "add_down_2_2": page("building-blocks", "A lower bound of a sum of two-limb numbers"),
    "add_up_2_2": page("building-blocks", "An upper bound of a sum of two-limb numbers"),
    "sub_down_2_2": page("building-blocks", "A lower bound of a difference of two-limb numbers"),
    "sub_up_2_2": page("building-blocks", "An upper bound of a difference of two-limb numbers"),
    "mul_dir_2_2": page("building-blocks", "Two bounds of a product of two-limb numbers"),
    "mul_ext_2_2": page("building-blocks", "Two bounds of a product of two bounds of intervals, two limbs"),
    # --- Building blocks: no public form -------------------------------------------------------
    "two_sum": page("building-blocks", "TwoSum: an exact sum as two limbs"),
    "two_prod": page("building-blocks", "TwoProd: an exact product as two limbs"),
    "mul_down_1": page("building-blocks", "A lower bound of a product of two limbs"),
    "mul_up_1": page("building-blocks", "An upper bound of a product of two limbs"),
    # traits<Expansion<T, 2>>::mul_limb is the bound of mul_2_1 (traits.hpp), which mul_2_1_entry claims too.
    "mul_2_1": page("building-blocks", "Product of a two-limb number and a limb",
                    traits=["traits<Expansion<T, 2>>::mul_limb"]),
    "mul_2_1_full": page("building-blocks", "Product of a two-limb number and a limb, with IEEE-like results"),
    "fast_two_sum": page("building-blocks", "Fast2Sum: an exact sum of ordered operands"),
    "two_prod_dekker": page("building-blocks", "Dekker's product: TwoProd without an FMA"),
    "split": page("building-blocks", "Veltkamp's split"),
    "radd": page("building-blocks", "An upper bound of a sum, for radii"),
    "two_sum_ord": page("building-blocks", "TwoSum by ordering: Fast2Sum of the operands ordered by magnitude"),
    "add_down_1": page("building-blocks", "A sum of two limbs rounded down"),
    "add_up_1": page("building-blocks", "A sum of two limbs rounded up"),
    "sub_down_1": page("building-blocks", "A difference of two limbs rounded down"),
    "sub_up_1": page("building-blocks", "A difference of two limbs rounded up"),
    # --- Milestone 2, the folds: the steps, the finishes, the exported bounds ---------------------
    "dot_step_1": page("arrays", "The step of a dot product of one limb, on stored arrays: one fused multiply-add"),
    "dot_entry_step_1": page("arrays", "The step of a dot product of one limb, on arrays of the program: one fused "
                             "multiply-add of the guarded elements",
                             form("dot(x, y)", V1, V1, result=R1, note=STEP_ORDER + " (loop `dot_1_entry`; each "
                                  "factor guarded, rule R3 on the factors of a fused operation)"),
                             form("dot(sequential, x, y)", SEQ, V1, V1, result=R1),
                             form("conv(x, y, z)", V1, V1, W1, result="bool", note="each coefficient a sequential "
                                  "`dot_1_entry` (loop `conv_1_entry`; each factor guarded)"),
                             # (S1) kairn::sum_square is dot(x, x): the same loop, x twice.
                             form("sum_square(x)", V1, result=R1, note=SUM_SQUARE),
                             form("sum_square(sequential, x)", SEQ, V1, result=R1)),
    "dot_step_2": page("arrays", "The step of a dot product of two limbs, on stored arrays (the centers of `bv_conv_2`)"),
    "dot_entry_step_2": page("arrays", "The step of a dot product of two limbs, on arrays of the program: the "
                             "product and the sum of the guarded elements",
                             form("dot(x, y)", V2, V2, result=R2, note=STEP_ORDER + " (loop `dot_2_entry`; every "
                                  "limb of each factor guarded, rule R3 on the factors of a fused operation)"),
                             form("dot(sequential, x, y)", SEQ, V2, V2, result=R2),
                             form("conv(x, y, z)", V2, V2, W2, result="bool", note="each coefficient a sequential "
                                  "`dot_2_entry` (loop `conv_2_entry`; every limb of each factor guarded)"),
                             # (S1) kairn::sum_square is dot(x, x): the same loop, x twice.
                             form("sum_square(x)", V2, result=R2, note=SUM_SQUARE),
                             form("sum_square(sequential, x)", SEQ, V2, result=R2)),
    "sum_entry_step_1": page("arrays", "The step of a sum of one limb, on an array of the program",
                             form("sum(x)", V1, result=R1, note=STEP_ORDER + " (loop `sum_1_entry`)"),
                             form("sum(sequential, x)", SEQ, V1, result=R1),
                             form("sum_fast(x)", V1, result=R1, note="for one limb, `sum(x)`")),
    "sum_entry_step_2": page("arrays", "The step of a sum of two limbs, on an array of the program",
                             form("sum(x)", V2, result=R2, note=STEP_ORDER + " (loop `sum_2_entry`)"),
                             form("sum(sequential, x)", SEQ, V2, result=R2)),
    "sum_fast_entry_step_2": page("arrays", "The step of a sum of two limbs with the fast addition, on an array of "
                                            "the program",
                                  form("sum_fast(x)", V2, result=R2, note=STEP_ORDER + " (loop `sum_fast_2_entry`)"),
                                  form("sum_fast(sequential, x)", SEQ, V2, result=R2)),
    # Stage S1: arrays.
    "sum_abs_entry_step_1": page("arrays", "The step of a sum of magnitudes of one limb, on an array of the program: "
                                           "the magnitude of the guarded element, added",
                                 form("sum_abs(x)", V1, result=R1, note=STEP_ORDER + " (loop `sum_abs_1_entry`)"),
                                 form("sum_abs(sequential, x)", SEQ, V1, result=R1)),
    "sum_abs_entry_step_2": page("arrays", "The step of a sum of magnitudes of two limbs, on an array of the "
                                           "program: the magnitude of the guarded element, added",
                                 form("sum_abs(x)", V2, result=R2, note=STEP_ORDER + " (loop `sum_abs_2_entry`)"),
                                 form("sum_abs(sequential, x)", SEQ, V2, result=R2)),
    "fold_finish_1": page("arrays", "The result of a fold of one limb: the state, or NaN",
                          form("A.sum()", A1, result=R1, note="the running sum of an accumulator, canonical; "
                               "the finish of the loops of `kairn/batch.hpp` too")),
    "fold_finish_2": page("arrays", "The result of a fold of two limbs: the state, or NaN",
                          form("A.sum()", A2, result=R2, note="the running sum of an accumulator, canonical; "
                               "the finish of the loops of `kairn/batch.hpp` too")),
    "bound_sum_1": page("arrays", "The bound of a sum of one limb, as a function of the number of additions",
                        form("traits<T>::sum(n)", "std::size_t", result="Bound<T>",
                             note="$m = n - 1$ (0 for $n = 0$), a count of `T` rounded up; `unit` is $g$"),
                        form("traits<T>::sum_height(h)", "std::size_t", result="Bound<T>", note="$m = h$")),
    "bound_sum_2": page("arrays", "The bound of a sum of two limbs, as a function of the number of additions",
                        form("traits<Expansion<T, 2>>::sum(n)", "std::size_t", result="Bound<T>",
                             note="$m = n - 1$ (0 for $n = 0$), a count of `T` rounded up; `unit` is $g$"),
                        form("traits<Expansion<T, 2>>::sum_height(h)", "std::size_t", result="Bound<T>",
                             note="$m = h$")),
    "bound_dot_1": page("arrays", "The bound of a dot product of one limb, as a function of the number of terms",
                        form("traits<T>::dot(n)", "std::size_t", result="Bound<T>",
                             note="$m = n$, a count of `T` rounded up; `unit` is $g$, `tiny` is $t$")),
    "bound_dot_2": page("arrays", "The bound of a dot product of two limbs, as a function of the number of terms",
                        form("traits<Expansion<T, 2>>::dot(n)", "std::size_t", result="Bound<T>",
                             note="$m = n$, a count of `T` rounded up; `unit` is $g$, `tiny` is $t$")),
    "sub_1_1": page("maps", "The difference of two numbers of one limb, rounded to nearest"),
    "add_entry_step_1": page("maps", "x + y of one limb, on arrays of the program",
                             form("add(x, y, z)", V1, V1, W1, result="bool", note=STEP + " (loop `add_1_entry`)"),
                             form("x + y", P1, P1, result=P1, group="packed", note=PACKED_ONE_LIMB),
                             form("x += y", P1, P1, result=P1, group="packed", note=PACKED_ONE_LIMB)),
    "sub_entry_step_1": page("maps", "x - y of one limb, on arrays of the program",
                             form("sub(x, y, z)", V1, V1, W1, result="bool", note=STEP + " (loop `sub_1_entry`)"),
                             form("x - y", P1, P1, result=P1, group="packed", note=PACKED_ONE_LIMB),
                             form("x -= y", P1, P1, result=P1, group="packed", note=PACKED_ONE_LIMB)),
    "add_entry_step_2": page("maps", "x + y of two limbs, on arrays of the program",
                             form("add(x, y, z)", V2, V2, W2, result="bool", note=STEP + " (loop `add_2_entry`)")),
    "sub_entry_step_2": page("maps", "x - y of two limbs, on arrays of the program",
                             form("sub(x, y, z)", V2, V2, W2, result="bool", note=STEP + " (loop `sub_2_entry`)")),
    "scale_step_1": page("maps", "x a of one limb, a of T",
                         form("scale(x, a, z)", V1, T, W1, result="bool", note=STEP + " (loop `scale_1`)"),
                         form("x * y", P1, P1, result=P1, group="packed", note=PACKED_PRODUCT),
                         form("x *= y", P1, P1, result=P1, group="packed", note=PACKED_PRODUCT)),
    "scale_step_2": page("maps", "x a of two limbs, a of T, on a stored array and scalar"),
    "scale_entry_step_2": page("maps", "x a of two limbs, a of T, on the guarded limbs and scalar",
                               form("scale(x, a, z)", V2, T, W2, result="bool", note=STEP + " (loop `scale_2_entry`; the "
                                    "limbs of each element and a guarded, rule R3 on the factors of a fused "
                                    "operation)")),
    "mul_pow2_step_1": page("maps", "x c of one limb, c a power of two",
                            form("mul_pow2(x, c, z)", V1, T, W1, result="bool", note=STEP + " (loop `mul_pow2_map_1`)")),
    "mul_pow2_step_2": page("maps", "x c of two limbs, c a power of two",
                            form("mul_pow2(x, c, z)", V2, T, W2, result="bool", note=STEP + " (loop `mul_pow2_map_2`)")),
    "axpy_step_1": page("maps", "a x + y of one limb, y stored"),
    "axpy_entry_step_1": page("maps", "a x + y of one limb, y of the program",
                              form("axpy(a, x, y, z)", T, V1, V1, W1, result="bool", note=STEP + " (loop `axpy_1_entry`)"),
                              traits=["traits<T>::axpy"]),
    "axpy_step_2": page("maps", "a x + y of two limbs, a, x and y stored"),
    "axpy_entry_step_2": page("maps", "a x + y of two limbs, a, x and y of the program, every limb guarded",
                              form("axpy(a, x, y, z)", E2, V2, V2, W2, result="bool", note=STEP + " (loop `axpy_2_entry`; "
                                   "every limb of a, x and y guarded, rule R3 and its factors of a fused operation)"),
                              traits=["traits<Expansion<T, 2>>::axpy"]),
    "axpy_step_2_1": page("maps", "a x + y of two limbs, a of T, a, x and y stored"),
    "axpy_entry_step_2_1": page("maps", "a x + y of two limbs, a of T, a, x and y of the program, guarded",
                                form("axpy(a, x, y, z)", T, V2, V2, W2, result="bool",
                                     note=STEP + " (loop `axpy_2_1_entry`; a and every limb of x and y guarded, "
                                     "rule R3 and its factors of a fused operation)"),
                                traits=["traits<Expansion<T, 2>>::axpy_limb"]),
    # --- Milestone 2, the folds of maxima (norm_upper_k) ---------------------------------------------
    "norm_combine": page("arrays", "The larger of two magnitudes, and the and of two masks"),
    "norm_step_1": page("arrays", "The step of the largest magnitude of an array of one limb"),
    "norm_step_2": page("arrays", "The step of the largest magnitude of an array of two limbs: its leading limb"),
    "norm_finish_1": page("arrays", "The result of a fold of maxima of one limb: the maximum, or NaN"),
    "norm_finish_2": page("arrays", "The result of a fold of maxima of two limbs: one step above the maximum, or NaN"),
    # --- Milestone 2, the accumulator ----------------------------------------------------------------
    "acc_add_1": page("arrays", "An accumulator of one limb: add a number of the program",
                      form("A.add(x)", A1, E1, result="void", note=ACC),
                      form("A.add(a)", A1, T, result="void")),
    "acc_add_2": page("arrays", "An accumulator of two limbs: add a number of the program",
                      form("A.add(x)", A2, E2, result="void", note=ACC),
                      form("A.add(a)", A2, T, result="void", note=TO_TWO_LIMBS)),
    "acc_mul_1": page("arrays", "An accumulator of one limb: add a product (its factors unguarded; "
                      "`add_product` calls `acc_mul_entry_1`)"),
    "acc_mul_entry_1": page("arrays", "An accumulator of one limb: add a product of the guarded factors",
                            form("A.add_product(x, y)", A1, E1, E1, result="void", note=ACC + "; not `constexpr`; "
                                 "each factor guarded (rule R3 on the factors of a fused operation)"),
                            form("A.add_product(a, b)", A1, T, T, result="void")),
    "acc_mul_2": page("arrays", "An accumulator of two limbs: add a product (its factors unguarded; "
                      "`add_product` calls `acc_mul_entry_2`)"),
    "acc_mul_entry_2": page("arrays", "An accumulator of two limbs: add a product of the guarded factors",
                            form("A.add_product(x, y)", A2, E2, E2, result="void", note=ACC + "; not `constexpr`; "
                                 "each limb of each factor guarded (rule R3 on the factors of a fused "
                                 "operation)"),
                            form("A.add_product(a, b)", A2, T, T, result="void", note=TO_TWO_LIMBS)),
    "acc_merge_1": page("arrays", "Two accumulators of one limb into one",
                        form("A.merge(B)", A1, A1, result="void", note="a node of the summation tree; the counts "
                             "added")),
    "acc_merge_2": page("arrays", "Two accumulators of two limbs into one",
                        form("A.merge(B)", A2, A2, result="void", note="a node of the summation tree; the counts "
                             "added")),
    "acc_radius_1": page("arrays", "The radius of an accumulator of one limb",
                         form("A.error_bound()", A1, result=T, note="with $(g, t)$ = `bound_dot_1` of the count "
                              "as a number of `T` rounded up, $+\\infty$ where a mask is false or a value is not "
                              "finite; not `constexpr`"),
                         form("A.ball()", A1, result=B1, note="the whole line where `error_bound()` is $+\\infty$")),
    "acc_radius_2": page("arrays", "The radius of an accumulator of two limbs",
                         form("A.error_bound()", A2, result=T, note="with $(g, t)$ = `bound_dot_2` of the count "
                              "as a number of `T` rounded up, $+\\infty$ where a mask is false or a value is not "
                              "finite; not `constexpr`"),
                         form("A.ball()", A2, result=B2, note="the whole line where `error_bound()` is $+\\infty$")),
    # --- Milestone 2, BallVector ---------------------------------------------------------------------
    "bv_add_radius_1": page("ball-vectors", "The radius of the sum or the difference of two BallVectors of one limb"),
    "bv_add_radius_2": page("ball-vectors", "The radius of the sum or the difference of two BallVectors of two limbs"),
    "bv_scale_radius_1": page("ball-vectors", "The radius of a BallVector of one limb times a number of T"),
    "bv_scale_radius_2": page("ball-vectors", "The radius of a BallVector of two limbs times a number of T"),
    "bv_scale_radius_entry_2": page("ball-vectors", "The radius of a BallVector of two limbs times a number of T, "
                                    "the number guarded"),
    "bv_center_entry_1": page("ball-vectors", "A center of one limb given to the constructor of a BallVector"),
    "bv_center_2": page("ball-vectors", "A center of two limbs given to the constructor of a BallVector"),
    "bv_center_entry_2": page("ball-vectors", "A center of two limbs given to the constructor of a BallVector, "
                              "each limb guarded"),
    "bv_scale_step_2": page("ball-vectors", "A center of two limbs times a number of T, the number guarded"),
    "bv_make_radius": page("ball-vectors", "The radius given to the constructor of a BallVector"),
    "bv_make_finish": page("ball-vectors", "The result of the constructor of a BallVector: the radius given, or NaN"),
    "neg_1": page("ball-vectors", "The negation of a number of T, the step of the negation of a BallVector"),
    "bv_neg_radius": page("ball-vectors", "The radius of the negation of a BallVector: the radius given"),
    "bv_mul_pow2_step_1": page("ball-vectors", "A center of one limb times a power of two, and whether it is exact"),
    "bv_mul_pow2_step_2": page("ball-vectors", "A center of two limbs times a power of two, and whether it is exact"),
    "bv_mul_pow2_radius": page("ball-vectors", "The radius of a BallVector times a power of two: exact when nothing "
                                               "underflows"),
    "conv_radius": page("ball-vectors", "The radius of the product of two polynomials whose coefficients are BallVectors"),
    "bv_conv_finish": page("ball-vectors", "The result of the product of two BallVectors: the radius, or NaN"),
    # --- The round-up interval (kairn/upward.hpp, docs/developer/design/upward.md) --------------------
    # Every kernel is reached through kairn::upward::Interval<T> (the design page, "The interface",
    # says which operation calls which kernel); the sum, the difference, the product, the negation
    # and the operations with a number also through the functions on arrays, which run the array
    # form of the same kernel (the design page, "The printers").
    "upward_make_1": page(
        "upward", "A round-up interval from two values of T",
        form("upward::Interval<T>(lo, hi)", T, T, result=U, note=UPWARD_EXACT),
        form("upward::Interval<T>(a)", T, result=U,
             note="implicit; $l_o = h_i = a$, so the whole line for an infinite $a$ or a NaN, as `Interval<T, 1>(a)`; "
                  + UPWARD_EXACT),
        form("from_bounds(lo, hi)", T, T, result=U,
             note="`upward::Interval<T>::from_bounds(lo, hi)`, the same set as `upward::Interval<T>(lo, hi)`, under "
                  "the name of the default type; " + UPWARD_EXACT)),
    "upward_from_interval_1": page(
        "upward", "A round-up interval from an interval of the default type",
        form("upward::Interval<T>(X)", I1, result=U,
             note="explicit: no conversion between the two types is implicit; `X` canonical, checked when "
                  "`KAIRN_CHECKS` is 1; " + UPWARD_EXACT),
        form("X / Y", U, U, result=U, note="the conversion of the default quotient ([interval_div_1](interval_div_1.md)); "
             "exact"),
        form("sqrt(X)", U, result=U, note="the conversion of the default root ([interval_sqrt_1](interval_sqrt_1.md)); "
             "exact")),
    "upward_to_interval_1": page(
        "upward", "A round-up interval as an interval of the default type",
        form("X.to_interval()", U, result=I1,
             note="its bounds after a barrier, so that a computation of the default types on the result happens after "
                  "the most recent boundary of a scope ([Code next to a scope's boundary](" + UPWARD_CONCEPT_PAGE +
                  "#code-next-to-a-scopes-boundary)); " + UPWARD_EXACT),
        form("X.lower()", U, result=T, note="$-x_n$, the lower bound; $+\\infty$ for the empty set; " + UPWARD_EXACT),
        form("X.upper()", U, result=T, note="$x_u$, the upper bound; $-\\infty$ for the empty set; " + UPWARD_EXACT),
        form("X / Y", U, U, result=U, note="the operands of the default quotient ([interval_div_1](interval_div_1.md)); "
             "exact"),
        form("sqrt(X)", U, result=U, note="the operand of the default root ([interval_sqrt_1](interval_sqrt_1.md)); "
             "exact")),
    "upward_neg_1": page(
        "upward", "The negation of a round-up interval",
        form("-X", U, result=U, note="the two lanes exchanged; " + UPWARD_EXACT),
        form("neg(z, x)", UW, UR, result="void", note=UPWARD_ARRAYS),
        form("t - X", T, U, result=U, note="$-(X + (-t))$, with [`upward_add_num_1`](upward_add_num_1.md): " +
             UPWARD_COMPOSED + "; " + UPWARD_ROUNDS)),
    "upward_add_1": page(
        "upward", "Sum of two round-up intervals",
        form("X + Y", U, U, result=U, note="one addition of the two lanes; " + UPWARD_ROUNDS),
        form("X += Y", U, U, result=U, note=UPWARD_ROUNDS),
        form("add(z, x, y)", UW, UR, UR, result="void", note=UPWARD_ARRAYS)),
    "upward_sub_1": page(
        "upward", "Difference of two round-up intervals",
        form("X - Y", U, U, result=U, note="one addition of `X` and the lanes of `Y` exchanged; " + UPWARD_ROUNDS),
        form("X -= Y", U, U, result=U, note=UPWARD_ROUNDS),
        form("sub(z, x, y)", UW, UR, UR, result="void", note=UPWARD_ARRAYS)),
    "upward_mul_1": page(
        "upward", "Product of two round-up intervals",
        form("X * Y", U, U, result=U, note="four products of two lanes and three maxima; " + UPWARD_ROUNDS),
        form("X *= Y", U, U, result=U, note=UPWARD_ROUNDS),
        form("mul(z, x, y)", UW, UR, UR, result="void", note=UPWARD_ARRAYS)),
    "upward_add_num_1": page(
        "upward", "A round-up interval plus a number of T",
        form("X + t", U, T, result=U, note=UPWARD_ROUNDS),
        form("t + X", T, U, result=U, note=UPWARD_EXCHANGED + "; " + UPWARD_ROUNDS),
        form("X += t", U, T, result=U, note=UPWARD_ROUNDS),
        form("X - t", U, T, result=U, note="$X + (-t)$: " + UPWARD_COMPOSED + "; " + UPWARD_ROUNDS),
        form("X -= t", U, T, result=U, note="$X + (-t)$, as `X - t`; " + UPWARD_ROUNDS),
        form("t - X", T, U, result=U, note="$-(X + (-t))$, with [`upward_neg_1`](upward_neg_1.md): " +
             UPWARD_COMPOSED + "; " + UPWARD_ROUNDS),
        form("add(z, x, t)", UW, UR, T, result="void", note="one `t` for every element; " + UPWARD_ARRAYS)),
    "upward_mul_num_1": page(
        "upward", "A round-up interval times a number of T",
        form("X * t", U, T, result=U, note=UPWARD_ROUNDS),
        form("t * X", T, U, result=U, note=UPWARD_EXCHANGED + "; " + UPWARD_ROUNDS),
        form("X *= t", U, T, result=U, note=UPWARD_ROUNDS),
        form("mul(z, x, t)", UW, UR, T, result="void", note="one `t` for every element; " + UPWARD_ARRAYS)),
    "upward_hull_1": page(
        "upward", "The hull of two round-up intervals",
        form("X.hull(Y)", U, U, result=U, note=UPWARD_EXACT)),
    "upward_intersection_1": page(
        "upward", "The intersection of two round-up intervals",
        form("X.intersection(Y)", U, U, result=U, note=UPWARD_EXACT)),
    "upward_empty_1": page(
        "upward", "Whether a round-up interval is empty",
        form("X.is_empty()", U, result="bool", note=UPWARD_EXACT)),
    "upward_entire_1": page(
        "upward", "Whether a round-up interval is the whole line",
        form("X.is_whole()", U, result="bool", note=WHOLE + "; " + UPWARD_EXACT)),
    "upward_contains_1": page(
        "upward", "Whether a point is a member of a round-up interval",
        form("X.contains(t)", U, T, result="bool", note=UPWARD_EXACT),
        form("member(t, X)", T, U, result="Trit", note=MEMBER_EXACT + "; " + UPWARD_EXACT)),
    "upward_subset_1": page(
        "upward", "Whether a round-up interval is a subset of another",
        form("Y.contains(X)", U, U, result="bool", note="whether $Y \\supseteq X$: the kernel with `X` first; " +
             UPWARD_EXACT),
        form("ieee1788::subset(X, Y)", U, U, result="bool", note="the relation subset of IEEE 1788; " + UPWARD_EXACT)),
    "upward_positive_1": page(
        "upward", "Whether every member of a round-up interval is positive",
        form("X.certainly_positive()", U, result="bool", note=UPWARD_EXACT)),
    "upward_negative_1": page(
        "upward", "Whether every member of a round-up interval is negative",
        form("X.certainly_negative()", U, result="bool", note=UPWARD_EXACT)),
    "upward_zero_1": page(
        "upward", "Whether a round-up interval is [0, 0]",
        form("X.certainly_zero()", U, result="bool", note=UPWARD_EXACT)),
    "upward_less_1": page(
        "upward", "The three-valued X < Y of round-up intervals",
        form("less(X, Y)", U, U, result="Trit", note=UPWARD_EXACT),
        form("greater(Y, X)", U, U, result="Trit", note=UPWARD_EXCHANGED + "; " + UPWARD_EXACT)),
    "upward_less_equal_1": page(
        "upward", "The three-valued X <= Y of round-up intervals",
        form("less_equal(X, Y)", U, U, result="Trit", note=UPWARD_EXACT),
        form("greater_equal(Y, X)", U, U, result="Trit", note=UPWARD_EXCHANGED + "; " + UPWARD_EXACT)),
    "upward_equal_1": page(
        "upward", "The three-valued X = Y of round-up intervals",
        form("equal(X, Y)", U, U, result="Trit", note=UPWARD_EXACT),
        form("not_equal(X, Y)", U, U, result="Trit", note=OPPOSITE + "; " + UPWARD_EXACT)),
    "upward_rel_equal_1": page(
        "upward", "The relation equal of IEEE 1788, round-up intervals",
        form("ieee1788::equal(X, Y)", U, U, result="bool", note=UPWARD_EXACT)),
    # The quotients and the square root of two limbs (stage S2, docs/developer/design/divsqrt.md): the
    # cores in the group of kairn::finite, the full kernels in the arithmetic, as the products' are.
    # div_2_1 and div_2_1_full are parts of their entry forms, which guard the divisor first (rule R3,
    # the factors of a fused operation), as mul_2_1 and mul_2_1_full are. recip(x) is 1 / x: the
    # kernel of a / y with a = 1.
    "div_2_2": page(
        "finite", "Quotient of two two-limb numbers, finite core",
        form("finite::div(x, y)", E2, E2, result=E2, note=CORE + "; requires $y \\ne 0$"),
        traits=["traits<Expansion<T, 2>>::div"]),
    "div_2_1_entry": page(
        "finite", "Quotient of a two-limb number by a limb, finite core",
        form("finite::div(x, a)", E2, T, result=E2, note=CORE + "; requires $a \\ne 0$; $a$ is guarded "
             "([rule R3](../developer/architecture.md#the-kernel-ir))"),
        form("finite::div(x, y)", E2, E1, result=E2, note=ONE),
        traits=["traits<Expansion<T, 2>>::div_limb"]),
    "div_1_2": page(
        "finite", "Quotient of a limb by a two-limb number, finite core",
        form("finite::div(a, y)", T, E2, result=E2, note=CORE + "; requires $y \\ne 0$; $a$ is guarded "
             "([rule R3](../developer/architecture.md#the-kernel-ir))"),
        form("finite::div(x, y)", E1, E2, result=E2, note=ONE),
        form("finite::recip(y)", E2, result=E2, note="$a = 1$: the same call as `finite::div(T(1), y)`"),
        traits=["traits<Expansion<T, 2>>::limb_div", "traits<Expansion<T, 2>>::recip"]),
    "sqrt_2": page(
        "finite", "Square root of a two-limb number, finite core",
        form("finite::sqrt(x)", E2, result=E2, note=CORE + "; requires $x > 0$"),
        traits=["traits<Expansion<T, 2>>::sqrt"]),
    "div_2_2_full": page(
        "arithmetic", "Quotient of two two-limb numbers",
        form("x / y", E2, E2, result=E2),
        form("x /= y", E2, E2, result=E2)),
    "div_2_1_full_entry": page(
        "arithmetic", "Quotient of a two-limb number by a limb",
        form("x / a", E2, T, result=E2, note="the divisor is guarded ([rule R3](../developer/architecture.md#the-kernel-ir))"),
        form("x /= a", E2, T, result=E2),
        form("x / y", E2, E1, result=E2, note=ONE),
        form("x /= y", E2, E1, result=E2, note=ONE)),
    "div_1_2_full": page(
        "arithmetic", "Quotient of a limb by a two-limb number",
        form("a / y", T, E2, result=E2, note="$a$ is guarded ([rule R3](../developer/architecture.md#the-kernel-ir))"),
        form("x / y", E1, E2, result=E2, note=ONE),
        form("recip(y)", E2, result=E2, note="$a = 1$: the same call as `T(1) / y`")),
    "sqrt_2_full": page(
        "arithmetic", "Square root of a two-limb number",
        form("sqrt(x)", E2, result=E2, note="`kairn::sqrt`, found by argument-dependent lookup for an "
             "`Expansion<T, 2>`; it takes nothing else, so `std::sqrt` of a `T` is unchanged")),
    "div_2_1": page("building-blocks", "Quotient of a two-limb number by a limb"),
    "div_2_1_full": page("building-blocks", "Quotient of a two-limb number by a limb, with IEEE-like results"),
    # The experimental four-limb number (kairn/experimental/expansion4.hpp): each operator is the core
    # of its kernel followed by the fix-up of the two-limb full kernels, written in the header.
    "add_4_4": page(
        "experimental", "Sum of two four-limb numbers (experimental header)",
        form("x + y", E4, E4, result=E4, note=E4_OP_PROVED),
        form("x + a", E4, T, result=E4, note=E4_CONVERTED_PROVED),
        form("a + x", T, E4, result=E4, note=E4_CONVERTED_PROVED),
        form("x + y2", E4, E2, result=E4, note=E4_CONVERTED_PROVED),
        form("x += y", E4, E4, result=E4, note=E4_OP_PROVED)),
    "sub_4_4": page(
        "experimental", "Difference of two four-limb numbers (experimental header)",
        form("x - y", E4, E4, result=E4, note=E4_OP_PROVED),
        form("x - a", E4, T, result=E4, note=E4_CONVERTED_PROVED),
        form("a - x", T, E4, result=E4, note=E4_CONVERTED_PROVED),
        form("x -= y", E4, E4, result=E4, note=E4_OP_PROVED),
        form("x < y", E4, E4, result="bool", note=E4_COMPARE),
        form("x == y", E4, E4, result="bool", note=E4_COMPARE)),
    "mul_4_4": page(
        "experimental", "Product of two four-limb numbers (experimental)",
        form("x * y", E4, E4, result=E4, note=E4_OP + "; not `constexpr`"),
        form("x * a", E4, T, result=E4, note=E4_CONVERTED + "; not `constexpr`"),
        form("a * x", T, E4, result=E4, note=E4_CONVERTED + "; not `constexpr`"),
        form("x * y2", E4, E2, result=E4, note=E4_CONVERTED + "; not `constexpr`"),
        form("x *= y", E4, E4, result=E4, note=E4_OP + "; not `constexpr`")),
    "sqr_4": page(
        "experimental", "Square of a four-limb number (experimental)",
        form("square(x)", E4, result=E4, note=E4_OP + "; not `constexpr`; no published bound: the constant is "
             "the product's, claimed by Kairn")),
    "upward_rel_interior_1": page(
        "upward", "The relation interior of IEEE 1788, round-up intervals",
        form("ieee1788::interior(X, Y)", U, U, result="bool", note=UPWARD_EXACT)),
    "upward_rel_disjoint_1": page(
        "upward", "The relation disjoint of IEEE 1788, round-up intervals",
        form("ieee1788::disjoint(X, Y)", U, U, result="bool", note=UPWARD_EXACT)),
}


def exact(group, does, *forms, kernel="none"):
    return {"group": group, "does": does, "forms": list(forms), "kernel": kernel}


# Operations that call no kernel. `does` is what the header comment says the operation does.
EXACT = [
    exact("construction", "zero",
          form("Expansion<T, K>()", result="Expansion<T, K>")),
    exact("construction", "the value $a$",
          form("Expansion<T, 1>(a)", T, result=E1)),
    exact("construction", "the limb $p_0$: every value of `T` is a one-limb number",
          form("Expansion<T, 1>::from_limbs(p)", "const T*", result=E1),
          form("Expansion<T, 1>::from_limbs_unchecked(p)", "const T*", result=E1)),
    exact("construction", "the limbs, most significant first; a limb written directly must not be "
          "a product the compiler can see, and the pair written must be canonical",
          form("x.limb[i]", "Expansion<T, K>", result="T")),
    exact("construction", "the point 0: center 0, radius 0",
          form("Ball<T, K>()", result="Ball<T, K>")),
    exact("construction", "the whole line: center 0, radius $+\\infty$",
          form("Ball<T, K>::whole()", result="Ball<T, K>")),
    exact("construction", "the empty set: every limb a NaN",
          form("Ball<T, K>::empty()", result="Ball<T, K>")),
    exact("construction", "the center; 0 for the whole line, NaN limbs for the empty set",
          form("X.center()", "Ball<T, K>", result="Expansion<T, K>")),
    exact("construction", "the radius; $+\\infty$ for the whole line, a NaN for the empty set",
          form("X.radius()", "Ball<T, K>", result="T")),
    exact("construction", "whether it is a finite ball (its radius is finite)",
          form("X.is_finite()", "Ball<T, K>", result="bool")),
    exact("construction", "whether it is the whole line (its radius is $+\\infty$)",
          form("X.is_whole()", "Ball<T, K>", result="bool")),
    exact("construction", "whether it is the empty set (its radius is a NaN)",
          form("X.is_empty()", "Ball<T, K>", result="bool")),
    exact("construction", "the midpoint of the interface Ball shares with Interval: the center",
          form("X.midpoint()", "Ball<T, K>", result="Expansion<T, K>")),
    exact("intervals", "the point 0: $[0, 0]$",
          form("Interval<T, K>()", result="Interval<T, K>")),
    exact("intervals", "the empty set: $(+\\infty, -\\infty)$",
          form("Interval<T, K>::empty()", result="Interval<T, K>")),
    exact("intervals", "the whole line: $[-\\infty, +\\infty]$",
          form("Interval<T, K>::whole()", result="Interval<T, K>")),
    exact("intervals", "whether it is a nonempty bounded interval (both bounds finite, tested on the bit "
          "patterns of their leading limbs): false for the empty set, the whole line and the half-lines, "
          "the meaning of a ball's `is_finite()`",
          form("X.is_finite()", "Interval<T, K>", result="bool")),
    exact("intervals", "the stored bounds; $+\\infty$ and $-\\infty$ for the empty set",
          form("X.lower(), X.upper()", "Interval<T, K>", result="Expansion<T, K>"),
          form("X.lower_as<T>(), X.upper_as<T>()", I1, result=T)),
    # The round-up interval (kairn/upward.hpp): constants, a load and a store, a test of bit
    # patterns, the scopes, pass() and the self-check.
    exact("upward", "the point 0: $[0, 0]$, the pair $(+0, +0)$",
          form("upward::Interval<T>()", result=U)),
    exact("upward", "the empty set, $(\\mathrm{NaN}, \\mathrm{NaN})$, and the whole line, $(+\\infty, +\\infty)$",
          form("upward::Interval<T>::empty(), upward::Interval<T>::whole()", result=U)),
    exact("upward", "the stored pair $(u, n)$ read from `p[0]`, `p[1]` (one load; a canonical state, checked when "
          "`KAIRN_CHECKS` is 1) and written there (one store), every bit kept",
          form("upward::Interval<T>::from_limbs(p), X.to_limbs(p)", "const T*", result=U)),
    exact("upward", "whether both lanes are finite, from their bit patterns: a nonempty bounded interval; not "
          "machine-checked",
          form("X.is_finite()", U, result="bool")),
    exact("upward", "the two arrays of a view, the upper bounds and the negated lower bounds, and its length; owns "
          "nothing ([The functions on arrays](../concepts/upward.md#the-functions-on-arrays))",
          form("upward::View<T>(upper, nlower, n)", "T*", "T*", "std::size_t", result=UW)),
    exact("upward", "the rounding mode upward (`Scope`) or to nearest (`NearestScope`) for the scope's lifetime, with "
          "flush to zero and denormals-are-zero off, and what it found restored at its end "
          "([The scopes](../concepts/upward.md#the-scopes))",
          form("kairn::upward::Scope, kairn::upward::NearestScope", result="a scope")),
    exact("upward", "`v`, the same bits, after a barrier: a computation on the result happens after the most recent "
          "boundary of a scope ([Code next to a scope's boundary](../concepts/upward.md#code-next-to-a-scopes-boundary))",
          form("pass(v)", "T, upward::Interval<T> or Interval<T, 1>", result="the same type")),
    exact("upward", "the self-check of the file that calls it ([The self-check](../concepts/upward.md#the-self-check))",
          form("self_test()", result="Status"), kernel="every kernel of the family, on fixed operands"),
    exact("construction", "$-1$, $0$ or $+1$: the comparisons of `T` with zero; $0$ for a zero and for NaN",
          form("sign(x)", E1, result="int")),
    exact("comparisons", "the order of `T`: exact, unordered when an operand is NaN",
          form("x <=> y", E1, E1, result="std::partial_ordering")),
    exact("construction", "whether the leading limb is finite",
          form("isfinite(x)", "Expansion<T, K>", result="bool")),
    exact("construction", "whether the leading limb is a NaN, or an infinity (a canonical number is then (NaN, NaN), "
          "or $(\\pm\\infty, 0)$); and its sign bit, which tells the sign of a value that is not a zero or a NaN",
          form("isnan(x), isinf(x), signbit(x)", "Expansion<T, K>", result="bool")),
    exact("construction", "the properties of the type: those of `T` for one limb; for two, written by hand from the "
          "definition of a canonical pair ($2p$ digits, the largest canonical pair, $2u^2$, ...), with no kernel and no "
          "statement",
          form("std::numeric_limits<X>::max() ...", result="X")),
    exact("construction", "whether every limb is finite and, for two limbs, $x_0 + x_1$ rounds to $x_0$",
          form("is_normalized(x)", "Expansion<T, K>", result="bool")),
    exact("ball", "the center and the radius together, for code written for intervals and balls alike",
          form("X.mid_rad()", "Ball<T, K>", result="MidRad<T, K>")),
    exact("ball", "whether a three-valued answer is yes, and whether it is not no ([One enclosure "
          "interface](enclosure.md#three-valued-answers))",
          form("certainly(t), possibly(t)", "Trit", result="bool")),
    exact("arithmetic", "the IEEE 754 operation of `T`: exact",
          form("-x", E1, result=E1),
          form("abs(x)", E1, result=E1)),
    exact("comparisons", "the comparison of `T`: exact; false if an operand is NaN (true for `!=`)",
          form("x < y, x > y, x <= y, x >= y, x == y, x != y", E1, E1, result="bool")),
    exact("conversions", "$x$ itself, or $\\lvert x\\rvert$ for `abs_upper`",
          form("to_nearest(x), to_down(x), to_up(x), abs_upper(x)", E1, result=T)),
    exact("construction", "$q = \\mathrm{num}/\\mathrm{den}$ as `X`: $\\mathrm{RN}(q)$ for one limb, for two the "
          "normalized pair of value $\\mathrm{RN}(q) + \\mathrm{RN}(q - \\mathrm{RN}(q))$; the smallest error "
          "bound of `T` and whether it is exact. Integer arithmetic, in constant expressions too; specified "
          "exactly, not machine-checked ([Constants from fractions](rational.md))",
          form("rational<X>(num, den)", "long long", "long long", result="Constant<X>")),
    exact("construction", "`rational<X>(n, 1)` ([Constants from fractions](rational.md))",
          form("integer<X>(n)", "long long", result="Constant<X>")),
    exact("construction", "whether `c` is what `rational<X>(num, den)` returns, decided with multiplications and "
          "comparisons of integers ([the check](rational.md#the-check))",
          form("is_rational_result(c, num, den)", "Constant<X>", "long long", "long long", result="bool")),
    # Packed (kairn/packed.hpp) and the containers (kairn/soa.hpp): the kernels are those of the
    # operations of Expansion of the same name, in every lane; their pages are the forms' pages.
    exact("packed", "in each lane, the operation of `Expansion<T, 2>` of the same name, with its statement; a "
          "`Packed<T, 1>` operand is the limb of the mixed forms",
          form("x + y, x - y, x * y, x / y, x += y, x -= y, x *= y, x /= y, -x, abs(x), add_fast(x, y), "
               "ldexp(x, n), half(x), recip(x), sqrt(x)", P2, P2, result=P2),
          form("x + a, a + x, x - a, a - x, x * a, a * x, x / a, a / x", P2, P1, result=P2),
          kernel="that of `Expansion` ([Packed](packed.md#the-operations))"),
    exact("packed", "in each lane, the comparison of `Expansion`: a mask of W truth values",
          form("x < y, x > y, x <= y, x >= y, x == y, x != y", PK, PK, result="PackedMask<T>"),
          kernel="that of `Expansion`, or none for one limb"),
    exact("packed", "in each lane, the conversion of `Expansion<T, 2>` to one limb",
          form("to_nearest(x), to_down(x), to_up(x), abs_upper(x), Packed<T, 1>(x)", P2, result=P1),
          kernel="that of `Expansion`"),
    exact("packed", "in each lane, the function of `kairn::finite` of the same name: the core, without the fix-up",
          form("finite::add, finite::sub, finite::mul, finite::div, finite::add_fast, finite::ldexp, "
               "finite::recip, finite::sqrt", P2, PK, result=P2),
          kernel="that of `Expansion`"),
    exact("packed", "one limb: the operations that do not round, the exact operations of `T`, as for "
          "`Expansion<T, 1>` (its arithmetic calls kernels of its own: [Packed](packed.md#one-limb))",
          form("-x, abs(x), x < y, x == y, to_nearest(x), to_down(x), to_up(x), abs_upper(x)", P1, P1, result=P1)),
    exact("packed", "moves: zero, one number in every lane, a lane read or written, a select by a mask; limbs "
          "copied, nothing computed",
          form("Packed<T, K>(), Packed<T, K>::broadcast(x), p.lane(i), p.set_lane(i, x), select(m, a, b)", PK,
               result=PK)),
    exact("packed", "whether every lane, some lane, or lane i of a mask is true; and, or and not, lane by lane "
          "(`&`, the bar, `!`)",
          form("all(m), any(m), m.lane(i), m & n, !m", "PackedMask<T>", result="bool")),
    exact("packed", "W numbers from arrays, or into them, unaligned; a two-limb load is `from_limbs` in each lane "
          "(guarded, and checked with `KAIRN_CHECKS`); the tail with `load_partial` and `store_partial`",
          form("Packed<T, 2>::load(x0, x1), p.store(x0, x1), load_partial(x0, x1, n, fill)", "const T*", "const T*",
               result=P2),
          kernel="`make_2_limbs` (a load), or none"),
    exact("packed", "element i of an array of numbers, read as `from_limbs` (checked with `KAIRN_CHECKS`) or "
          "written (limbs copied); W of them as a `Packed` ([Arrays of numbers](soa.md))",
          form("v[i], v.get(i), v.set(i, x), v.load(i), v.store(i, p)", "SoAView<T, K>", "std::size_t",
               result="Expansion<T, K>"),
          kernel="`make_2_limbs` (a read), or none"),
]

# Stage S1 added to kairn::ieee1788 the standard's names of operations whose kernels had pages before
# (isEmpty, isEntire, isMember, mid, rad), and inf and sup, which call no kernel; and X.is_finite()
# of an interval now calls interval_common_1 or interval_common_2, whose pages have it, so it is no
# longer an operation without a kernel. Written here, after the tables, so that the entries above are
# left as they were; fold them into those entries when the stage is merged.
for _i, _e, _k in ((I1, E1, 1), (I2, E2, 2)):
    _then = ROUNDS_CONSTEXPR if _k == 1 else ROUNDS
    KERNELS["interval_empty_%d" % _k]["forms"].append(
        form("ieee1788::isEmpty(X)", _i, result="bool", note="the standard's name of `X.is_empty()`; " + EXACT_INTERVAL))
    KERNELS["interval_entire_%d" % _k]["forms"].append(
        form("ieee1788::isEntire(X)", _i, result="bool", note="the standard's name of `X.is_whole()`; " + EXACT_INTERVAL))
    KERNELS["interval_contains_%d" % _k]["forms"] += [
        form("ieee1788::isMember(t, X)", _e, _i, result="bool",
             note="the standard's name of `X.contains(t)`; " + EXACT_INTERVAL),
        form("ieee1788::isMember(t, X)", T, _i, result="bool",
             note="the standard's name of `X.contains(t)`; " + ("" if _k == 1 else POINT_TWO + "; ") + EXACT_INTERVAL)]
    KERNELS["interval_mid_rad_%d" % _k]["forms"] += [
        form("ieee1788::mid(X)", _i, result=_e, note="the standard's name of `X.midpoint()`; " + MIDRAD_TWICE + "; " + _then),
        form("ieee1788::rad(X)", _i, result=T, note="the standard's name of `X.radius()`; " + MIDRAD_TWICE + "; " + _then)]
EXACT = [x for x in EXACT if not (x["group"] == "intervals" and [f["code"] for f in x["forms"]] == ["X.is_finite()"])]
EXACT += [
    exact("intervals", "the stored bounds under the standard's names; $+\\infty$ and $-\\infty$ for the empty set, "
          "the sign of a zero bound as stored",
          form("ieee1788::inf(X), ieee1788::sup(X)", "Interval<T, K>", result="Expansion<T, K>")),
]

# The round-up interval of two limbs (kairn/upward2.hpp, kairn::upward::Interval<double, 2>): its
# kernels have claims of their own (gen/claims_upward2.json) and pages of their own, printed apart from
# the others'; `double` only. Every form is in namespace kairn::upward.
U2 = "upward::Interval<double, 2>"
UW2 = "upward::View<double, 2>"
UR2 = "upward::View<const double, 2>"
U21 = "upward::Interval<double>"
I22 = "Interval<double, 2>"
D = "double"
UPWARD2_ARRAYS = ("a function on arrays, called by its qualified name (`kairn::upward::add` and the others): element "
                  "by element on views of four plain arrays, the heads and the second limbs of the upper bounds and "
                  "of the negated lower bounds, with the kernel's form on arrays; as for one limb, it holds its own "
                  "scope, so it may be called where the mode is to nearest, the views have the same length, and `z` "
                  "has, for each view read, the same four arrays (in place) or none that overlaps them, its own four "
                  "not overlapping each other ([Two limbs](" + UPWARD_CONCEPT_PAGE + "#two-limbs)); not `constexpr`")
UPWARD2_THROUGH_DEFAULT = ("this conversion of its %s; the default interval's %s between the conversions, "
                           "computed to nearest inside a scope of its own that writes the control register on entry "
                           "and on exit, the result converted upward after it, each bound moved outward by at most "
                           "$4u^2$ of it, one theorem (`upward_%s_2_contains`); %s" + UPWARD_ROUNDS)
UPWARD2_NEAREST = ("rounds to nearest: outside every upward scope, or inside a `kairn::upward::NearestScope`; its "
                   "limbs pass through a barrier; not `constexpr`")

UPWARD2_KERNELS = {
    # --- Constructors and conversions -------------------------------------------------------------
    "upward_make_2": page(
        "upward2", "A round-up interval of two limbs from two values of double",
        form("upward::Interval<double, 2>(lo, hi)", D, D, result=U2, note=UPWARD_EXACT),
        form("upward::Interval<double, 2>(a)", D, result=U2,
             note="implicit; $\\mathit{lo} = \\mathit{hi} = a$, so the whole line for an infinite $a$ or a NaN, as "
                  "`Interval<double, 2>(a)`; " + UPWARD_EXACT),
        form("from_bounds(lo, hi)", D, D, result=U2,
             note="`upward::Interval<double, 2>::from_bounds(lo, hi)`, the same set as "
                  "`upward::Interval<double, 2>(lo, hi)`, under the name of the default type; " + UPWARD_EXACT)),
    "upward_from_upward1_2": page(
        "upward2", "A round-up interval of one limb as two limbs",
        form("upward::Interval<double, 2>(X)", U21, result=U2, note="explicit; " + UPWARD_EXACT)),
    "upward_to_upward1_2": page(
        "upward2", "A round-up interval of two limbs as one limb",
        form("upward::Interval<double>(X)", U2, result=U21,
             note="explicit, a constructor of `kairn/upward.hpp`; the heads: the narrowest interval of one limb that "
                  "contains $X$; " + UPWARD_EXACT)),
    "upward_from_interval_2": page(
        "upward2", "A round-up interval of two limbs from a default interval of two limbs",
        form("from_interval(X)", I22, result=U2, note="`kairn::upward::from_interval(X)`; " + UPWARD_ROUNDS),
        form("X / Y", U2, U2, result=U2, note=UPWARD2_THROUGH_DEFAULT % (
            "result", "quotient (`interval_div_2`)", "div", "also `X / t`, `t / X`, `X /= Y`, `X /= t` and "
            "`recip(Y)`, with `Interval(t)` and `Interval(1)`; ")),
        form("sqrt(X)", U2, result=U2, note=UPWARD2_THROUGH_DEFAULT % ("result", "root (`interval_sqrt_2`)", "sqrt",
                                                                       ""))),
    "upward_to_interval_2": page(
        "upward2", "A default interval of two limbs from a round-up interval of two limbs",
        form("to_interval(X)", U2, result=I22, note="`kairn::upward::to_interval(X)`; " + UPWARD2_NEAREST),
        form("X / Y", U2, U2, result=U2, note=UPWARD2_THROUGH_DEFAULT % (
            "operands", "quotient (`interval_div_2`)", "div", "")),
        form("sqrt(X)", U2, result=U2, note=UPWARD2_THROUGH_DEFAULT % ("operand", "root (`interval_sqrt_2`)", "sqrt",
                                                                       ""))),
    "upward_bounds_2": page(
        "upward2", "The bounds of a round-up interval of two limbs, rounded outward",
        form("X.lower()", U2, result=D, note="$z_l$, the lower bound rounded down; " + UPWARD_EXACT),
        form("X.upper()", U2, result=D, note="$z_u$, the upper bound rounded up; " + UPWARD_EXACT)),
    # --- Predicates -----------------------------------------------------------------------------
    "upward_empty_2": page(
        "upward2", "Whether a round-up interval of two limbs is empty",
        form("X.is_empty()", U2, result="bool", note=UPWARD_EXACT)),
    "upward_positive_2": page(
        "upward2", "Whether a round-up interval of two limbs is certainly positive",
        form("X.certainly_positive()", U2, result="bool", note=UPWARD_EXACT)),
    "upward_negative_2": page(
        "upward2", "Whether a round-up interval of two limbs is certainly negative",
        form("X.certainly_negative()", U2, result="bool", note=UPWARD_EXACT)),
    "upward_zero_2": page(
        "upward2", "Whether a round-up interval of two limbs contains zero",
        form("X.contains_zero()", U2, result="bool", note=UPWARD_EXACT)),
    # --- Arithmetic -----------------------------------------------------------------------------
    "upward_neg_2": page(
        "upward2", "The negation of a round-up interval of two limbs",
        form("-X", U2, result=U2, note=UPWARD_EXACT),
        form("t - X", D, U2, result=U2,
             note="$-(X + (-t))$, with `upward_add_num_2`; " + UPWARD_COMPOSED + "; " + UPWARD_ROUNDS)),
    "upward_add_2": page(
        "upward2", "The sum of two round-up intervals of two limbs",
        form("X + Y", U2, U2, result=U2, note=UPWARD_ROUNDS),
        form("X += Y", U2, U2, result=U2, note=UPWARD_ROUNDS),
        form("add(z, x, y)", UW2, UR2, UR2, result="void", note=UPWARD2_ARRAYS)),
    "upward_sub_2": page(
        "upward2", "The difference of two round-up intervals of two limbs",
        form("X - Y", U2, U2, result=U2, note=UPWARD_ROUNDS),
        form("X -= Y", U2, U2, result=U2, note=UPWARD_ROUNDS),
        form("sub(z, x, y)", UW2, UR2, UR2, result="void", note=UPWARD2_ARRAYS)),
    "upward_add_num_2": page(
        "upward2", "A round-up interval of two limbs plus a double",
        form("X + t", U2, D, result=U2, note=UPWARD_ROUNDS),
        form("t + X", D, U2, result=U2, note=UPWARD_EXCHANGED + "; " + UPWARD_ROUNDS),
        form("X += t", U2, D, result=U2, note=UPWARD_ROUNDS),
        form("X - t", U2, D, result=U2, note="$X + (-t)$, an exact negation of $t$; " + UPWARD_ROUNDS),
        form("X -= t", U2, D, result=U2, note="$X + (-t)$; " + UPWARD_ROUNDS),
        form("t - X", D, U2, result=U2,
             note="$-(X + (-t))$, with `upward_neg_2`; " + UPWARD_COMPOSED + "; " + UPWARD_ROUNDS)),
    "upward_mul_2": page(
        "upward2", "The product of two round-up intervals of two limbs",
        form("X * Y", U2, U2, result=U2,
             note="where a leading product is not finite and below the largest finite `double` in magnitude, the "
                  "kernel calls `upward_mul_special_2`; " + UPWARD_ROUNDS),
        form("X *= Y", U2, U2, result=U2, note=UPWARD_ROUNDS)),
    "upward_mul_special_2": page(
        "upward2", "The product of two round-up intervals of two limbs, its slow path",
        form("X * Y", U2, U2, result=U2,
             note="through `upward_mul_2`, which calls this kernel where a leading product is not finite and below "
                  "the largest finite `double` in magnitude (an operand empty or unbounded, $0 \\cdot \\infty$, an "
                  "overflow); " + UPWARD_ROUNDS)),
    "upward_mul_num_2": page(
        "upward2", "A round-up interval of two limbs times a double",
        form("X * t", U2, D, result=U2, note=UPWARD_ROUNDS),
        form("t * X", D, U2, result=U2, note=UPWARD_EXCHANGED + "; " + UPWARD_ROUNDS),
        form("X *= t", U2, D, result=U2, note=UPWARD_ROUNDS)),
    "upward_mul_sel2_2": page(
        "upward2", "The product of two round-up intervals of two limbs, on arrays",
        form("mul(z, x, y)", UW2, UR2, UR2, result="void",
             note="the same statement as the operator's `upward_mul_2`, whose result it may differ from in the last "
                  "bits; " + UPWARD2_ARRAYS)),
    "upward_sqr_2": page(
        "upward2", "The square of a round-up interval of two limbs",
        form("sqr(X)", U2, result=U2,
             note="`kairn::upward::sqr(X)`, tighter than `X * X` where $X$ contains zero in its interior; "
                  + UPWARD_ROUNDS)),
    "upward_width_2": page(
        "upward2", "The width of a round-up interval of two limbs, rounded up",
        form("width(X)", U2, result=D, note="`kairn::upward::width(X)`; " + UPWARD_ROUNDS)),
    "upward_radius_2": page(
        "upward2", "The radius of a round-up interval of two limbs, rounded up",
        form("radius(X)", U2, result=D, note="`kairn::upward::radius(X)`; " + UPWARD_ROUNDS)),
}

# The operations of kairn/upward2.hpp that call no kernel of two limbs.
EXACT += [
    exact("upward2", "the point 0: $[0, 0]$, every limb $+0$",
          form("upward::Interval<double, 2>()", result=U2)),
    exact("upward2", "the empty set, every limb a NaN, and the whole line, $(+\\infty, 0)$ twice",
          form("upward::Interval<double, 2>::empty(), upward::Interval<double, 2>::whole()", result=U2)),
    exact("upward2", "the limbs $(u_h, n_h, u_l, n_l)$ read from `p[0]` to `p[3]` (a canonical state, checked when "
          "`KAIRN_CHECKS` is 1) and written there, every bit kept",
          form("upward::Interval<double, 2>::from_limbs(p), X.to_limbs(p)", "const double*", result=U2)),
    exact("upward2", "whether both heads are finite, from their bit patterns: a nonempty bounded interval; not "
          "machine-checked",
          form("X.is_finite()", U2, result="bool")),
    exact("upward2", "the four arrays of a view, the heads and the second limbs of the upper bounds and of the "
          "negated lower bounds, and its length; owns nothing ([Two limbs](../concepts/upward.md#two-limbs))",
          form("upward::View<double, 2>(upper_heads, upper_tails, nlower_heads, nlower_tails, n)", "double*",
               "double*", "double*", "double*", "std::size_t", result=UW2)),
    exact("upward2", "`X`, the same bits, after a barrier on its registers: a computation on the result happens after "
          "the most recent boundary of a scope ([Code next to a scope's boundary](../concepts/upward.md#code-next-to-a-scopes-boundary))",
          form("pass(X)", U2, result=U2)),
]

# The round-up interval of four limbs (kairn/upward4.hpp, kairn::upward::Interval<double, 4>): its
# kernels have claims of their own (gen/claims_upward4.json) and pages of their own, printed apart from
# the others', as for two limbs; `double` only. Every form is in namespace kairn::upward. The header
# names the kernel of each operation (docs/developer/design/upward-k.md, "The other kernels"); the
# conversion to the default type, to_interval, has no kernel of its own: it is upward_to_upward2_4,
# then upward_to_interval_2 of two limbs.
U4 = "upward::Interval<double, 4>"
UW4 = "upward::View<double, 4>"
UR4 = "upward::View<const double, 4>"
UPWARD4_ARRAYS = ("a function on arrays, called by its qualified name (`kairn::upward::add` and the others): element "
                  "by element on views of eight plain arrays, the four limbs of the upper bounds and of the negated "
                  "lower bounds, with the kernel's form on arrays; as for one and two limbs, it holds its own scope, so "
                  "it may be called where the mode is to nearest, the views have the same length, and `z` has, for "
                  "each view read, the same eight arrays (in place) or none that overlaps them, its own eight not "
                  "overlapping each other ([Four limbs](" + UPWARD_CONCEPT_PAGE + "#four-limbs)); not `constexpr`")

UPWARD4_KERNELS = {
    # --- Constructors and conversions -------------------------------------------------------------
    "upward_make_4": page(
        "upward4", "A round-up interval of four limbs from two values of double",
        form("upward::Interval<double, 4>(lo, hi)", D, D, result=U4, note=UPWARD_EXACT),
        form("upward::Interval<double, 4>(a)", D, result=U4,
             note="implicit; $\\mathit{lo} = \\mathit{hi} = a$, so the whole line for an infinite $a$ or a NaN, as "
                  "`Interval<double, 2>(a)`; " + UPWARD_EXACT),
        form("from_bounds(lo, hi)", D, D, result=U4,
             note="`upward::Interval<double, 4>::from_bounds(lo, hi)`, the same set as "
                  "`upward::Interval<double, 4>(lo, hi)`, under the name of the default type; " + UPWARD_EXACT)),
    "upward_from_upward1_4": page(
        "upward4", "A round-up interval of one limb as four limbs",
        form("upward::Interval<double, 4>(X)", U21, result=U4, note="explicit; " + UPWARD_EXACT)),
    "upward_from_upward2_4": page(
        "upward4", "A round-up interval of two limbs as four limbs",
        form("upward::Interval<double, 4>(X)", U2, result=U4, note="explicit; " + UPWARD_EXACT)),
    "upward_to_upward1_4": page(
        "upward4", "A round-up interval of four limbs as one limb",
        form("upward::Interval<double>(X)", U4, result=U21,
             note="explicit, a constructor of `kairn/upward.hpp`; the heads: the narrowest interval of one limb that "
                  "contains $X$; " + UPWARD_EXACT)),
    "upward_to_upward2_4": page(
        "upward4", "A round-up interval of four limbs as two limbs",
        form("upward::Interval<double, 2>(X)", U4, result=U2,
             note="explicit, a constructor of `kairn/upward2.hpp`; the first two limbs of each bound: the narrowest "
                  "interval of two limbs that contains $X$; " + UPWARD_EXACT),
        form("to_interval(X)", U4, result=I22,
             note="`kairn::upward::to_interval(X)`: this kernel, then "
                  "[`upward_to_interval_2`](upward_to_interval_2.md) of two limbs on its result, a composition of the "
                  "two not machine-checked as one statement; " + UPWARD2_NEAREST)),
    "upward_from_interval_4": page(
        "upward4", "A round-up interval of four limbs from a default interval of two limbs",
        form("from_interval<4>(X)", I22, result=U4,
             note="`kairn::upward::from_interval<4>(X)`, the number of limbs given (`from_interval(X)` is the "
                  "conversion to two limbs); " + UPWARD_ROUNDS)),
    "upward_bounds_4": page(
        "upward4", "The bounds of a round-up interval of four limbs, rounded outward",
        form("X.lower()", U4, result=D, note="$z_l$, the lower bound rounded down; " + UPWARD_EXACT),
        form("X.upper()", U4, result=D, note="$z_u$, the upper bound rounded up; " + UPWARD_EXACT)),
    # --- Predicates -----------------------------------------------------------------------------
    "upward_empty_4": page(
        "upward4", "Whether a round-up interval of four limbs is empty",
        form("X.is_empty()", U4, result="bool", note=UPWARD_EXACT)),
    "upward_positive_4": page(
        "upward4", "Whether a round-up interval of four limbs is certainly positive",
        form("X.certainly_positive()", U4, result="bool", note=UPWARD_EXACT)),
    "upward_negative_4": page(
        "upward4", "Whether a round-up interval of four limbs is certainly negative",
        form("X.certainly_negative()", U4, result="bool", note=UPWARD_EXACT)),
    "upward_zero_4": page(
        "upward4", "Whether a round-up interval of four limbs contains zero",
        form("X.contains_zero()", U4, result="bool", note=UPWARD_EXACT)),
    # --- Arithmetic -----------------------------------------------------------------------------
    "upward_neg_4": page(
        "upward4", "The negation of a round-up interval of four limbs",
        form("-X", U4, result=U4, note=UPWARD_EXACT),
        form("t - X", D, U4, result=U4,
             note="$-(X + (-t))$, with `upward_add_num_4`; " + UPWARD_COMPOSED + "; " + UPWARD_ROUNDS)),
    "upward_add_4": page(
        "upward4", "The sum of two round-up intervals of four limbs",
        form("X + Y", U4, U4, result=U4, note=UPWARD_ROUNDS),
        form("X += Y", U4, U4, result=U4, note=UPWARD_ROUNDS),
        form("add(z, x, y)", UW4, UR4, UR4, result="void", note=UPWARD4_ARRAYS)),
    "upward_sub_4": page(
        "upward4", "The difference of two round-up intervals of four limbs",
        form("X - Y", U4, U4, result=U4, note=UPWARD_ROUNDS),
        form("X -= Y", U4, U4, result=U4, note=UPWARD_ROUNDS),
        form("sub(z, x, y)", UW4, UR4, UR4, result="void", note=UPWARD4_ARRAYS)),
    "upward_add_num_4": page(
        "upward4", "A round-up interval of four limbs plus a double",
        form("X + t", U4, D, result=U4, note=UPWARD_ROUNDS),
        form("t + X", D, U4, result=U4, note=UPWARD_EXCHANGED + "; " + UPWARD_ROUNDS),
        form("X += t", U4, D, result=U4, note=UPWARD_ROUNDS),
        form("X - t", U4, D, result=U4, note="$X + (-t)$, an exact negation of $t$; " + UPWARD_ROUNDS),
        form("X -= t", U4, D, result=U4, note="$X + (-t)$; " + UPWARD_ROUNDS),
        form("t - X", D, U4, result=U4,
             note="$-(X + (-t))$, with `upward_neg_4`; " + UPWARD_COMPOSED + "; " + UPWARD_ROUNDS)),
    "upward_mul_4": page(
        "upward4", "The product of two round-up intervals of four limbs",
        form("X * Y", U4, U4, result=U4,
             note="where a leading product is not finite and below the largest finite `double` in magnitude, the "
                  "kernel calls `upward_mul_special_4`; " + UPWARD_ROUNDS),
        form("X *= Y", U4, U4, result=U4, note=UPWARD_ROUNDS),
        form("mul(z, x, y)", UW4, UR4, UR4, result="void",
             note="each element the set the operator gives, the same statement (the bits of the NaNs of an empty set "
                  "may differ); " + UPWARD4_ARRAYS)),
    "upward_mul_special_4": page(
        "upward4", "The product of two round-up intervals of four limbs, its slow path",
        form("X * Y", U4, U4, result=U4,
             note="through `upward_mul_4`, which calls this kernel where a leading product is not finite and below "
                  "the largest finite `double` in magnitude (an operand empty or unbounded, $0 \\cdot \\infty$, an "
                  "overflow); " + UPWARD_ROUNDS)),
    "upward_mul_num_4": page(
        "upward4", "A round-up interval of four limbs times a double",
        form("X * t", U4, D, result=U4, note=UPWARD_ROUNDS),
        form("t * X", D, U4, result=U4, note=UPWARD_EXCHANGED + "; " + UPWARD_ROUNDS),
        form("X *= t", U4, D, result=U4, note=UPWARD_ROUNDS)),
    "upward_sqr_4": page(
        "upward4", "The square of a round-up interval of four limbs",
        form("sqr(X)", U4, result=U4,
             note="`kairn::upward::sqr(X)`, tighter than `X * X` where $X$ contains zero in its interior; "
                  + UPWARD_ROUNDS)),
    "upward_width_4": page(
        "upward4", "An upper bound of the width of a round-up interval of four limbs",
        form("width(X)", U4, result=D, note="`kairn::upward::width(X)`; " + UPWARD_ROUNDS)),
    "upward_radius_4": page(
        "upward4", "An upper bound of the radius of a round-up interval of four limbs",
        form("radius(X)", U4, result=D, note="`kairn::upward::radius(X)`; " + UPWARD_ROUNDS)),
}

# The operations of kairn/upward4.hpp that call no kernel of four limbs.
EXACT += [
    exact("upward4", "the point 0: $[0, 0]$, every limb $+0$",
          form("upward::Interval<double, 4>()", result=U4)),
    exact("upward4", "the empty set, every limb a NaN, and the whole line, $(+\\infty, 0, 0, 0)$ twice",
          form("upward::Interval<double, 4>::empty(), upward::Interval<double, 4>::whole()", result=U4)),
    exact("upward4", "the limbs $(u_0, n_0, u_1, n_1, u_2, n_2, u_3, n_3)$ read from `p[0]` to `p[7]` (a canonical "
          "state, checked when `KAIRN_CHECKS` is 1) and written there, every bit kept",
          form("upward::Interval<double, 4>::from_limbs(p), X.to_limbs(p)", "const double*", result=U4)),
    exact("upward4", "whether both heads are finite, from their bit patterns: a nonempty bounded interval; not "
          "machine-checked",
          form("X.is_finite()", U4, result="bool")),
    exact("upward4", "the eight arrays of a view, the four limbs of the upper bounds and of the negated lower bounds, "
          "and its length; owns nothing ([Four limbs](../concepts/upward.md#four-limbs))",
          form("upward::View<double, 4>(u0, u1, u2, u3, n0, n1, n2, n3, n)", "double*", "double*", "double*",
               "double*", "double*", "double*", "double*", "double*", "std::size_t", result=UW4)),
    exact("upward4", "`X`, the same bits, after a barrier on its registers: a computation on the result happens after "
          "the most recent boundary of a scope ([Code next to a scope's boundary](../concepts/upward.md#code-next-to-a-scopes-boundary))",
          form("pass(X)", U4, result=U4)),
]

# The round-up interval of any number of limbs (kairn/upward_k.hpp, kairn::upward::Interval<T, K>):
# the kernels of the generic template, include/kairn/gen/upward_generic.hpp, each with one statement
# for every number of limbs k from the least it needs (gen/claims_upward_k.json,
# proofs/gen/UpwardKStatements.v) and a page of its own; `float` and `double`, the K of the type the
# k of the statement. The type at K = 2 and K = 4 is that of two and four limbs, with their kernels:
# the forms here are those of every other K. Beside its forms, each entry has `gives`, the short text
# of the index, `computes`, the guarantee its page states in words, and `member`, the term of the
# statement's conclusion `in_upward_k ZU ZN member` that the words are about (docs/tools/reference.py
# refuses an entry whose statement does not have it). The slow path of the products, mul_special_k,
# has no statement of its own (the claims' without_statement) and so no page.
UK = "upward::Interval<T, K>"
UWK = "upward::View<T, K>"
URK = "upward::View<const T, K>"
UK_SOUND = "; no distance to the range claimed"
UPWARDK_ARRAYS = ("a function on arrays, called by its qualified name (`kairn::upward::add` and the others): element "
                  "by element on views of $2K$ plain arrays, the $K$ limbs of the upper bounds and of the negated lower "
                  "bounds, each element the operator's result on it, bit for bit (the same kernel on each element in "
                  "turn, no form on arrays of its own); it holds its own scope, so it may be called where the mode is "
                  "to nearest, the views have the same length, and `z` has, for each view read, the same $2K$ arrays "
                  "(in place) or none that overlaps them, its own not overlapping each other ([Any number of limbs]("
                  + UPWARD_CONCEPT_PAGE + "#any-number-of-limbs)); not `constexpr`")


def kpage(title, gives, computes, member, *forms):
    """A kernel of the generic template: its page, with the short text of the index, the guarantee in
    words, and the term of the statement the words are about."""
    return dict(page("upwardk", title, *forms), gives=gives, computes=computes, member=member)


def kcomputes(each, of, bounded):
    """The guarantee of a generic kernel of soundness only, in words."""
    return ("A canonical state of $K$ limbs that contains $%s$ for every %s; it is empty exactly when %s, and "
            "where it is bounded every member of the exact range is within $\\Omega$, the largest finite number of "
            "`T`, in magnitude; no distance from its bounds to those of the exact range is claimed." % (of, each, bounded))


UPWARDK_KERNELS = {
    "upward_neg_k": kpage(
        "The negation of a round-up interval of K limbs",
        "a canonical state of $K$ limbs that contains every $-x$; exactly the range",
        "A canonical state of $K$ limbs that contains $-x$ for every $x \\in X$, its bounds exactly those of the "
        "range: the lanes exchanged, no operation rounds. It is empty exactly when $X$ is, and bounded exactly when "
        "every member of the range is within $\\Omega$ in magnitude.",
        "(- x)",
        form("-X", UK, result=UK, note=UPWARD_EXACT),
        form("t - X", T, UK, result=UK,
             note="$-(X + (-t))$, with `upward_add_num_k`; " + UPWARD_COMPOSED + "; " + UPWARD_ROUNDS)),
    "upward_add_k": kpage(
        "The sum of two round-up intervals of K limbs",
        "a canonical state of $K$ limbs that contains every $x + y$" + UK_SOUND,
        kcomputes("$x \\in X$, $y \\in Y$", "x + y", "an operand is"),
        "(x + y)",
        form("X + Y", UK, UK, result=UK, note=UPWARD_ROUNDS),
        form("X += Y", UK, UK, result=UK, note=UPWARD_ROUNDS),
        form("add(z, x, y)", UWK, URK, URK, result="void", note=UPWARDK_ARRAYS)),
    "upward_sub_k": kpage(
        "The difference of two round-up intervals of K limbs",
        "a canonical state of $K$ limbs that contains every $x - y$" + UK_SOUND,
        kcomputes("$x \\in X$, $y \\in Y$", "x - y", "an operand is"),
        "(x - y)",
        form("X - Y", UK, UK, result=UK, note="the sum with the lanes of $Y$ exchanged; " + UPWARD_ROUNDS),
        form("X -= Y", UK, UK, result=UK, note=UPWARD_ROUNDS),
        form("sub(z, x, y)", UWK, URK, URK, result="void", note=UPWARDK_ARRAYS)),
    "upward_add_num_k": kpage(
        "A round-up interval of K limbs plus a number",
        "a canonical state of $K$ limbs that contains every $x + t'$" + UK_SOUND,
        kcomputes("$x \\in X$, $t' \\in \\langle t\\rangle$ (the members of the number $t$: itself if finite, "
                  "every real number for an infinity or a NaN)", "x + t'", "$X$ is"),
        "(x + t')",
        form("X + t", UK, T, result=UK, note=UPWARD_ROUNDS),
        form("t + X", T, UK, result=UK, note=UPWARD_EXCHANGED + "; " + UPWARD_ROUNDS),
        form("X += t", UK, T, result=UK, note=UPWARD_ROUNDS),
        form("X - t", UK, T, result=UK, note="$X + (-t)$, an exact negation of $t$; " + UPWARD_ROUNDS),
        form("X -= t", UK, T, result=UK, note="$X + (-t)$; " + UPWARD_ROUNDS),
        form("t - X", T, UK, result=UK,
             note="$-(X + (-t))$, with `upward_neg_k`; " + UPWARD_COMPOSED + "; " + UPWARD_ROUNDS)),
    "upward_mul_k": kpage(
        "The product of two round-up intervals of K limbs",
        "a canonical state of $K$ limbs that contains every $x \\cdot y$" + UK_SOUND,
        kcomputes("$x \\in X$, $y \\in Y$", "x \\cdot y", "an operand is"),
        "(x * y)",
        form("X * Y", UK, UK, result=UK,
             note="where a leading product is not finite and below the largest finite number in magnitude, the "
                  "kernel takes its slow path, `mul_special_k`, proved as part of it; " + UPWARD_ROUNDS),
        form("X *= Y", UK, UK, result=UK, note=UPWARD_ROUNDS),
        form("mul(z, x, y)", UWK, URK, URK, result="void", note=UPWARDK_ARRAYS)),
    "upward_mul_num_k": kpage(
        "A round-up interval of K limbs times a number",
        "a canonical state of $K$ limbs that contains every $x \\cdot t'$" + UK_SOUND,
        kcomputes("$x \\in X$, $t' \\in \\langle t\\rangle$", "x \\cdot t'", "$X$ is"),
        "(x * t')",
        form("X * t", UK, T, result=UK, note=UPWARD_ROUNDS),
        form("t * X", T, UK, result=UK, note=UPWARD_EXCHANGED + "; " + UPWARD_ROUNDS),
        form("X *= t", UK, T, result=UK, note=UPWARD_ROUNDS)),
    "upward_sqr_k": kpage(
        "The square of a round-up interval of K limbs",
        "a canonical state of $K$ limbs that contains every $x^2$" + UK_SOUND,
        kcomputes("$x \\in X$", "x^2", "$X$ is"),
        "(x * x)",
        form("sqr(X)", UK, result=UK,
             note="`kairn::upward::sqr(X)`, tighter than `X * X` where $X$ contains zero in its interior; "
                  + UPWARD_ROUNDS)),
}

# The operations of kairn/upward_k.hpp that call no generic kernel: moves of limbs, the kernels of one
# limb on the heads, the conversions of four and two limbs, and the width and the radius, made of
# two generic kernels.
EXACT += [
    exact("upwardk", "the point 0: $[0, 0]$, every limb $+0$; the empty set, every limb a NaN; the whole line, "
          "$(+\\infty, 0, \\dots, 0)$ twice",
          form("upward::Interval<T, K>(), upward::Interval<T, K>::empty(), upward::Interval<T, K>::whole()",
               result=UK)),
    exact("upwardk", "$[\\mathit{lo}, \\mathit{hi}]$ (and $[a, a]$) with the cases of the interval of one limb, "
          "every later limb a zero; " + UPWARD_EXACT,
          form("upward::Interval<T, K>(lo, hi), upward::Interval<T, K>(a), from_bounds(lo, hi)", T, T, result=UK),
          kernel="[`upward_make_1`](upward_make_1.md), then zero limbs"),
    exact("upwardk", "the limbs $(u_0, n_0, u_1, n_1, \\dots)$ read from `p[0]` to `p[2K - 1]` (a canonical state, "
          "checked when `KAIRN_CHECKS` is 1) and written there, every bit kept",
          form("upward::Interval<T, K>::from_limbs(p), X.to_limbs(p)", "const T*", result=UK)),
    exact("upwardk", "an interval of one number of limbs as another of the same `T` ($J = 1$, $2$, $4$ or another "
          "$K$ of the header): to more limbs the same set, zero limbs after its own; to fewer, the first limbs of each "
          "bound, an enclosure; explicit, moves only, argued on the design page and not machine-checked "
          "([Any number of limbs](../developer/design/upward-k.md#any-number-of-limbs))",
          form("upward::Interval<T, K>(X)", "upward::Interval<T, J>", result=UK),
          form("upward::Interval<T, J>(X)", UK, result="upward::Interval<T, J>")),
    exact("upwardk", "the bounds rounded outward from the heads, the empty set, the signs and whether $0$ is a "
          "member, as for one limb; " + UPWARD_EXACT,
          form("X.lower(), X.upper(), X.is_empty(), X.certainly_positive(), X.certainly_negative(), "
               "X.contains_zero()", UK, result="T, bool"),
          kernel="the kernels of one limb on the heads ([`upward_to_interval_1`](upward_to_interval_1.md), "
                 "[`upward_empty_1`](upward_empty_1.md), [`upward_positive_1`](upward_positive_1.md), "
                 "[`upward_negative_1`](upward_negative_1.md), [`upward_contains_1`](upward_contains_1.md))"),
    exact("upwardk", "whether both heads are finite, from their bit patterns: a nonempty bounded interval; not "
          "machine-checked",
          form("X.is_finite()", UK, result="bool")),
    exact("upwardk", "the default interval as $K$ limbs: the conversion of four limbs, its first three limbs for "
          "$K = 3$, zero limbs after it for $K > 4$; " + UPWARD_ROUNDS,
          form("from_interval<K>(X)", "Interval<T, 2>", result=UK),
          kernel="[`upward_from_interval_4`](upward_from_interval_4.md), then a move of limbs"),
    exact("upwardk", "the default interval around $X$: its first two limbs (an enclosure), then the conversion of "
          "two limbs; " + UPWARD2_NEAREST,
          form("to_interval(X)", UK, result="Interval<T, 2>"),
          kernel="a move of limbs, then [`upward_to_interval_2`](upward_to_interval_2.md)"),
    exact("upwardk", "an upper bound of the width: the head of the upper bound of $X - X$, at least the width, "
          "$+\\infty$ for a nonempty unbounded $X$, a NaN for the empty set; no bound from above claimed; "
          + UPWARD_ROUNDS,
          form("width(X)", UK, result="T"),
          kernel="[`upward_sub_k`](upward_sub_k.md) on $(X, X)$, then its head"),
    exact("upwardk", "an upper bound of the radius: the head of the upper bound of $(X - X) \\cdot 1/2$, at least "
          "half the width, with the cases of the width; no bound from above claimed; " + UPWARD_ROUNDS,
          form("radius(X)", UK, result="T"),
          kernel="[`upward_sub_k`](upward_sub_k.md), then [`upward_mul_num_k`](upward_mul_num_k.md) by $1/2$"),
    exact("upwardk", "the $2K$ arrays of a view, the $K$ limbs of the upper bounds and of the negated lower bounds, "
          "and its length; owns nothing ([Any number of limbs](../concepts/upward.md#any-number-of-limbs))",
          form("upward::View<T, K>(upper, nlower, n)", "std::array<T*, K>", "std::array<T*, K>", "std::size_t",
               result=UWK)),
    exact("upwardk", "`X`, the same bits, after a barrier on its registers: a computation on the result happens after "
          "the most recent boundary of a scope ([Code next to a scope's boundary](../concepts/upward.md#code-next-to-a-scopes-boundary))",
          form("pass(X)", UK, result=UK)),
]

PAGES = [
    ("construction", "Constants from fractions", "rational"),
    ("intervals", "One enclosure interface: intervals and balls", "enclosure"),
    ("upward", "The round-up interval: its kernels", "upward"),
    ("packed", "Packed numbers in registers", "packed"),
    ("packed", "Arrays of numbers: SoA and its views", "soa"),
    ("arrays", "Functions on arrays", "batch"),
    ("arrays", "The accumulator", "accumulator"),
    ("ball-vectors", "Ball vectors: BallVector and its views", "ball_vector"),
]

# BallVector (kairn/ball_vector.hpp): each operation is a loop over arrays, not a kernel, whose parts
# are the kernels of the group (LOOPS above); the rows of the index name the loop.
BVK = "BallVector<T, K, N>"
BVV = "BallVectorView<T, K>"
EXACT += [
    exact("ball-vectors", "the ball vector of the centers and the radius given; the whole space when the radius "
          "is negative, a NaN or +inf, or a center is not finite ([Ball vectors](ball_vector.md#construction))",
          form("BallVector<T, K, N>(c, r)", "std::array<Expansion<T, K>, N>", T, result=BVK),
          form("BallVectorView<T, K>(c, r)", "SoAView<T, K>", "T&", result=BVV),
          kernel="the loop `bv_make_k`"),
    exact("ball-vectors", "the point 0, the whole space, a copy of a view, the views; the radius, a center, entry "
          "i as a `Ball` (a copy); limbs copied, nothing computed",
          form("BallVector<T, K, N>(), whole(), x.view(), x.radius(), x.center(i), x.entry(i)", BVK, result=BVK)),
    exact("ball-vectors", "exactly the negated set ([Ball vectors](ball_vector.md#the-operations))",
          form("-x, neg(x, z)", BVK, result=BVK), kernel="the loop `bv_neg_k`"),
    exact("ball-vectors", "an enclosure of every sum or difference of members, entry by entry",
          form("x + y, x - y, x += y, x -= y, add(x, y, z), sub(x, y, z)", BVK, BVK, result=BVK),
          kernel="the loops `bv_add_k`, `bv_sub_k`"),
    exact("ball-vectors", "an enclosure of every member times a",
          form("x * a, a * x, x *= a, scale(x, a, z)", BVK, T, result=BVK), kernel="the loop `bv_scale_k`"),
    exact("ball-vectors", "every member times 2^n, exactly when nothing underflows",
          form("ldexp(x, n), half(x), ldexp(x, n, z), half(x, z)", BVK, "int", result=BVK),
          kernel="the loop `bv_mul_pow2_k`, two or three calls beyond the powers of two of `T`"),
    exact("ball-vectors", "an enclosure of every a x + y: a composition of two loops made in the header",
          form("axpy(a, x, y), axpy(a, x, y, z)", T, BVK, BVK, result=BVK),
          kernel="the loops `bv_scale_k`, then `bv_add_k`"),
    exact("ball-vectors", "an enclosure of every coefficient of the product of members as polynomials, of "
          "N + M - 1 coefficients", form("convolution(x, y), convolution(x, y, z)", BVK, "BallVector<T, K, M>",
                                         result="BallVector<T, K, N + M - 1>"), kernel="the loop `bv_conv_k`"),
    exact("ball-vectors", "an upper bound of the magnitude of every entry of every member: a composition made in "
          "the header", form("norm_upper(x)", BVK, result=T), kernel="the loop `norm_upper_k`, then `add_up_entry`"),
]

# The exact operations of the experimental four-limb number (kairn/experimental/expansion4.hpp:
# EXPERIMENTAL, NOT VERIFIED). Written by hand in the header, not generated: the claims language
# states the value of a result for one and two limbs only, so no kernel can claim them. Each is
# argued in the header, checked exhaustively in formats of 2 to 5 bits
# (experiments/expansion4/py/exact_ops.py) and tested against exact arithmetic in float and double
# (tests/experimental/check.cpp); none is proved.
E4_EXACT = "none: written by hand in the header, EXPERIMENTAL, NOT VERIFIED (argued and tested, not proved)"
EXACT += [
    exact("experimental", "the integer below, above, toward zero, nearest with ties away from zero, nearest with "
          "ties to even: exactly, as a canonical four-limb number; the limbs up to the first that is not an "
          "integer, that limb rounded, the rest zero, renormalized (Hida, Li and Bailey); infinities and NaN as "
          "they are",
          form("floor(x), ceil(x), trunc(x), round(x), roundeven(x)", E4, result=E4),
          kernel=E4_EXACT + "; uses the one-limb roundings and TwoSum"),
    exact("experimental", "IEEE 754's minimum and maximum: a NaN when either is a NaN, otherwise the smaller "
          "(larger) operand as it is, `x` when they are equal; no limb computed",
          form("min(x, y), max(x, y)", E4, E4, result=E4),
          kernel=E4_EXACT + "; the choice is `y < x` (`x < y`), which calls `sub_4_4`"),
    exact("experimental", "the order of the values as `std::partial_ordering`: less, greater or equivalent from "
          "the sign of the leading limb of `x - y`, as `x < y` reads it; unordered with a NaN; on infinities, "
          "the order of `T` on the leading limbs",
          form("x <=> y", E4, E4, result="std::partial_ordering"),
          kernel=E4_EXACT + "; calls `sub_4_4` once"),
    exact("experimental", "$-1$, $0$ or $+1$ from the leading limb (a normalized number is zero exactly when its "
          "leading limb is, and otherwise has its sign); $0$ for NaN",
          form("sign(x)", E4, result="int"), kernel=E4_EXACT),
    exact("experimental", "whether the leading limb is finite, a NaN, an infinity, negative: tests of its bit "
          "pattern, which for a canonical number classify the value (the sign of a zero is not specified)",
          form("isfinite(x), isnan(x), isinf(x), signbit(x)", E4, result="bool"), kernel=E4_EXACT),
    exact("experimental", "$x 2^n$ for every `n`: each limb scaled and rounded, guarded, then renormalized; within "
          "$\\eta$, exact when no limb's product falls below the normal range; finite when "
          "$\\lvert 2^n x\\rvert \\le \\Omega$",
          form("ldexp(x, n)", E4, "int", result=E4),
          kernel=E4_EXACT + "; uses the one-limb `ldexp` and TwoSum"),
    exact("experimental", "$x / 2$: `ldexp(x, -1)`",
          form("half(x)", E4, result=E4),
          kernel=E4_EXACT + "; uses the one-limb `ldexp` and TwoSum"),
    exact("experimental", "the largest (smallest) `T` not above (below) `x`: that of the leading pair "
          "$(x_0, x_1)$",
          form("to_down(x), to_up(x)", E4, result=T),
          kernel=E4_EXACT + "; the two-limb `to_down` and `to_up` on $(x_0, x_1)$"),
    exact("experimental", "the constants of `Expansion<T, 4>`, derived in the header from the definition of a "
          "normalized four-limb number (`digits` $= 4p$, `max()`, `epsilon()` $= 2u^4$, ...); `round_error()` "
          "rests on a bound that is tested, not proved",
          form("std::numeric_limits<Expansion<T, 4>>", result="constants"),
          kernel="none"),
]

# Stage S1: round-up intervals.
# The exact operations of the round-up interval of one limb (kairn/upward.hpp; the design page,
# "The exact operations of stage S1"): each reached through kairn::upward::Interval<T>, the free
# functions of the header and kairn::upward::ieee1788. The integer roundings are exact, but their
# sums are exact only under the mode upward: they run only inside an upward scope.
UPWARD_IN_SCOPE = ("exact, but only inside an upward scope ([The scopes](" + UPWARD_CONCEPT_PAGE + "#the-scopes)): "
                   "its sums are exact under the mode upward only; not `constexpr`")
KERNELS.update({
    "upward_abs_1": page(
        "upward", "The absolute value of a round-up interval",
        form("abs(X)", U, result=U, note="$[\\mathrm{mig}\\,X, \\mathrm{mag}\\,X]$; " + UPWARD_EXACT)),
    "upward_min_1": page(
        "upward", "The minimum of two round-up intervals",
        form("min(X, Y)", U, U, result=U, note="$[\\min(a, c), \\min(b, d)]$; " + UPWARD_EXACT)),
    "upward_max_1": page(
        "upward", "The maximum of two round-up intervals",
        form("max(X, Y)", U, U, result=U, note="$[\\max(a, c), \\max(b, d)]$; " + UPWARD_EXACT)),
    "upward_floor_1": page(
        "upward", "The floor of a round-up interval",
        form("floor(X)", U, result=U, note=UPWARD_IN_SCOPE)),
    "upward_ceil_1": page(
        "upward", "The ceiling of a round-up interval",
        form("ceil(X)", U, result=U, note=UPWARD_IN_SCOPE)),
    "upward_trunc_1": page(
        "upward", "The rounding toward zero of a round-up interval",
        form("trunc(X)", U, result=U, note=UPWARD_IN_SCOPE)),
    "upward_round_away_1": page(
        "upward", "The rounding to the nearest integer, ties away from zero, of a round-up interval",
        form("round(X)", U, result=U, note="as C `round`; IEEE 1788 calls it `roundTiesToAway`; " + UPWARD_IN_SCOPE)),
    "upward_round_even_1": page(
        "upward", "The rounding to the nearest integer, ties to even, of a round-up interval",
        form("roundeven(X)", U, result=U, note="as C23 `roundeven`; IEEE 1788 calls it `roundTiesToEven`; " +
             UPWARD_IN_SCOPE)),
    "upward_sqr_1": page(
        "upward", "The square of a round-up interval",
        form("sqr(X)", U, result=U, note="$\\{x^2 : x \\in X\\}$, tighter than `X * X` where $0$ is inside $X$; " +
             UPWARD_ROUNDS)),
    "upward_width_1": page(
        "upward", "The width of a round-up interval",
        form("width(X)", U, result=T, note="$b - a$ rounded up; NaN for the empty set; " + UPWARD_ROUNDS)),
    "upward_magnitude_1": page(
        "upward", "The magnitude of a round-up interval",
        form("X.magnitude()", U, result=T, note="IEEE 1788 calls it `mag`; NaN for the empty set; " + UPWARD_EXACT)),
    "upward_mignitude_1": page(
        "upward", "The mignitude of a round-up interval",
        form("X.mignitude()", U, result=T, note="IEEE 1788 calls it `mig`; NaN for the empty set; " + UPWARD_EXACT)),
    "upward_singleton_1": page(
        "upward", "Whether a round-up interval is one point",
        form("X.is_singleton()", U, result="bool", note="IEEE 1788 calls it `isSingleton`; " + UPWARD_EXACT)),
    "upward_common_1": page(
        "upward", "Whether a round-up interval is nonempty and bounded",
        form("X.is_common()", U, result="bool", note="IEEE 1788 calls it `isCommonInterval`; " + UPWARD_EXACT),
        form("X.is_finite()", U, result="bool", note="the same answer, from the bits, with no kernel of its own; "
             "the runner of the header judges it as a form of this kernel; " + UPWARD_EXACT)),
    "upward_rel_less_1": page(
        "upward", "The relation less of IEEE 1788, round-up intervals",
        form("ieee1788::less(X, Y)", U, U, result="bool", note=UPWARD_EXACT)),
    "upward_rel_strict_less_1": page(
        "upward", "The relation strictLess of IEEE 1788, round-up intervals",
        form("ieee1788::strictLess(X, Y)", U, U, result="bool", note=UPWARD_EXACT)),
    "upward_rel_precedes_1": page(
        "upward", "The relation precedes of IEEE 1788, round-up intervals",
        form("ieee1788::precedes(X, Y)", U, U, result="bool", note=UPWARD_EXACT)),
    "upward_rel_strict_precedes_1": page(
        "upward", "The relation strictPrecedes of IEEE 1788, round-up intervals",
        form("ieee1788::strictPrecedes(X, Y)", U, U, result="bool", note=UPWARD_EXACT)),
})

# Stage S1: round-up intervals of several limbs.
# The exact operations of stage S1 on the round-up intervals of two and four limbs
# (kairn/upward2.hpp, kairn/upward4.hpp; docs/developer/design/upward-multi.md, "The exact
# operations of stage S1"): each one kernel that compares the bounds lexicographically and selects
# whole bounds, reached through kairn::upward::Interval<T, 2> and <T, 4>, the free functions of the
# headers and kairn::upward::ieee1788.
for _limbs, _u, _table in ((2, U2, UPWARD2_KERNELS), (4, U4, UPWARD4_KERNELS)):
    _family = "upward%d" % _limbs
    _of = "a round-up interval of %s limbs" % ("two" if _limbs == 2 else "four")
    _table.update({
        "upward_abs_%d" % _limbs: page(
            _family, "The absolute value of " + _of,
            form("abs(X)", _u, result=_u, note="$[\\mathrm{mig}\\,X, \\mathrm{mag}\\,X]$; " + UPWARD_EXACT)),
        "upward_min_%d" % _limbs: page(
            _family, "The minimum of two round-up intervals of %s limbs" % ("two" if _limbs == 2 else "four"),
            form("min(X, Y)", _u, _u, result=_u, note="$[\\min(a, c), \\min(b, d)]$; " + UPWARD_EXACT)),
        "upward_max_%d" % _limbs: page(
            _family, "The maximum of two round-up intervals of %s limbs" % ("two" if _limbs == 2 else "four"),
            form("max(X, Y)", _u, _u, result=_u, note="$[\\max(a, c), \\max(b, d)]$; " + UPWARD_EXACT)),
        "upward_common_%d" % _limbs: page(
            _family, "Whether " + _of + " is nonempty and bounded",
            form("X.is_common()", _u, result="bool", note="IEEE 1788 calls it `isCommonInterval`; " + UPWARD_EXACT),
            form("X.is_finite()", _u, result="bool", note="the same answer, from the bits of the heads, with no "
                 "kernel of its own; `api.upward%d.check` checks that the two agree; " % _limbs + UPWARD_EXACT)),
        "upward_rel_less_%d" % _limbs: page(
            _family, "The relation less of IEEE 1788, round-up intervals of %s limbs"
            % ("two" if _limbs == 2 else "four"),
            form("ieee1788::less(X, Y)", _u, _u, result="bool", note=UPWARD_EXACT)),
        "upward_rel_strict_less_%d" % _limbs: page(
            _family, "The relation strictLess of IEEE 1788, round-up intervals of %s limbs"
            % ("two" if _limbs == 2 else "four"),
            form("ieee1788::strictLess(X, Y)", _u, _u, result="bool", note=UPWARD_EXACT)),
    })
del _limbs, _u, _table, _family, _of
