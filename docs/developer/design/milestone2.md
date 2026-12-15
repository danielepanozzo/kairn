# Milestone 2 statements: intervals, the enclosure interface, batch kernels and BallVector

[Milestone 1](milestone1.md) gave numbers of one and two limbs their arithmetic, `Ball`, and a
defined behavior at overflow. Milestone 2 adds what a program needs to compute with sets and with
arrays: `Interval`, one interface shared by `Interval` and `Ball`, the building blocks as public
functions, constants built at compile time, sums and dot products over arrays with their bounds,
and `BallVector`. This page states what each of them will guarantee, before any of it is written.
It is the contract that the generator, the proofs, the oracle and the public headers of the
milestone are built against. Notation is that of [Numbers](phase0/numbers.md) and of
[Milestone 1 statements](milestone1.md); limbs are `float` and `double`, and $k$ is 1 or 2.

**What is proved, and what is not.** This page was written before any of it was implemented or
proved, and what it gives are *targets*: statements that I believe provable with the lemmas that
exist, for the reason given next to each. Two parts have moved since, and the page says so
where they are. The summation theorems of [Batch kernels](#batch-kernels) are proved: the bound
of a sum made in any order, the two orders in which a loop is emitted, and the bounds of the
sums and dot products of one and two limbs in those orders, in the real model. They are in
`proofs/theories/Folds.v`, `proofs/theories/Summation.v` and
`proofs/theories/SummationKernels.v`, and the sections concerned name the theorems. And
`rational` is written, though by its nature not proved;
[its section](#constants-at-compile-time) describes the header as it is. Every other statement
is a target still. Every listing was run through the generator's exact interpreter
and judged with exact rationals on every operand of small formats, or on samples where there are
too many; the scripts and their recorded output are in
[`experiments/milestone2/`](https://github.com/danielepanozzo/kairn/tree/main/experiments/milestone2),
and a number that comes from one of them names it. Such a run is evidence that a statement is not
wrong, never a proof of it. Where a point is not settled it is in the
[open questions](#open-questions).

**State at the end of the milestone, 2026-11-21.** The paragraph above is the state in which the
page was reviewed. Since, every kernel and every loop over arrays of this page has been generated
and proved, with three exceptions that are not generated and say so where they are: `bv_axpy_k`
and `bv_norm_upper_k`, which are compositions of generated kernels ([BallVector](#ballvector)),
and the conversions between limb types, which moved to Milestone 3
([Limbs of another type](#limbs-of-another-type)). `gen/kernels/` holds 223 kernels and 44 loops
over arrays, of which 160 kernels and the 44 loops are of this milestone, all with the status
`proved`, and the audits print the assumptions of 1 378 theorems (the `Print Assumptions` lines of
`proofs/gen/Audit.v`, `proofs/gen/IeeeAudit.v` and `proofs/audit/HandAudit.v`: 173, 302 and 903).
In which model, for the 160 kernels of this milestone:

- **101 have the generated statement of their claims in the IEEE model**, with overflow,
  infinities and NaN (`ieee_status: proved` in `gen/claims.json`). 86 are stated in that model
  only: the interval kernels, the kernels of the enclosure interface of a ball, the full kernels of
  the exact scaling of a ball, `mul_ext_2_2` and the finishes of the loops. 15 have a statement
  in the real model too: the sums and products of one limb rounded down and up and their entry
  forms, `mul_dir_1`, `next_up`, `next_down`, `radd_entry` and `bv_center_2`.
- **59 are stated in the real model**, and in the IEEE model as follows. 34 have generated
  statements for finite operands, proved (that the result is the real model's when it is finite,
  the claims, that the leading limb of the result is finite only if those of the operands are):
  the steps of the loops (`sub_1_1`, `neg_1` and `bv_center_entry_1` among them), the eight
  kernels of the accumulator, `two_sum_ord` and `fast_two_sum_entry`. 9 have theorems written by
  hand and no generated statement: the bounds of two limbs on which the interval kernels rest,
  `add_ball_2_2`, `add_down_2_2`, `add_up_2_2`, `sub_down_2_2`, `sub_up_2_2`, `mul_ball_2_2` and
  `mul_dir_2_2` (their values when finite, and thresholds below which they are finite), and
  `bound_dot_1`, `bound_dot_2` (the real model's values when finite). 5 have only the theorems of
  the two executions of a product: `bound_sum_1`, `bound_sum_2`, `ball_mul_pow2_1`,
  `ball_mul_pow2_2` and `bv_mul_pow2_radius`. 11 have no IEEE-model theorem of their own: the
  radius kernels of the ball vectors, `conv_radius`, the steps and the combination of the loop of
  maxima, whose models the IEEE-model theorems of the loops that contain them use, and
  `two_sum_entry`, the kernel of the public `two_sum`, which is stated for finite operands.
- **Every one of the 44 loops** has its generated statements in both models, proved.

(Corrected on 2026-11-21: this note first said that every kernel was proved in the real model and
in the IEEE model, and gave 1 299 theorems, the count at commit `7372767`.) The truth of what
each kernel computes and claims is its description in `gen/kernels/`, `gen/claims.json` and the
generated statements of `proofs/gen/`, read as
[the architecture page](../architecture.md#claims-of-milestone-2) says. Many listings and
statements changed on the way, because a proof found a statement false, a compiler fused or
duplicated an operation, or a rule of the generator refused a form; each change is marked where
it is, with its date, and the first text is kept where it is part of the record. Where this page
asks more than is claimed, a note headed **Claimed less than this page asks** says what is
claimed and proved, and the owner rules on each. The public headers of this tree are those of
`Interval`, `Ball`, the building blocks and `rational`, and those of `Packed` and the containers
(`kairn/packed.hpp`, `kairn/soa.hpp`, [Packed type and containers](#packed-type-and-containers)):
no public function calls the folds, the bounds as functions of $n$, the accumulator or the ball
vectors yet (the list
`KAIRN_NOT_PUBLIC_YET` of `tests/CMakeLists.txt`), so what this page says of those headers is
still a design.

**State on 2026-11-22.** The headers of the functions on arrays, of the accumulator and of the
ball vectors are public (`kairn/batch.hpp`, `kairn/accumulator.hpp`, `kairn/ball_vector.hpp`;
[Batch kernels](#batch-kernels), [BallVector](#ballvector)), so the last sentence above no longer
holds: `KAIRN_NOT_PUBLIC_YET` names three steps of `axpy` on stored arrays and nothing else. Also
since the state of 2026-11-21, each with its row in
[the decisions log](phase0/decisions.md#decisions-log):

- **Rule R3 is strict for the factors of a fused operation**, by the owner's decision: a value of
  the program is guarded before it is a factor of a fused operation with a non-zero addend, after
  compilers were measured fusing a program's product into `two_prod`, `mul_down`, `mul_up` and the
  products of two limbs by a `T` when the other factor is 1 or −1
  ([Architecture](../architecture.md#the-kernel-ir), rule R3, "The factors of a fused operation"). The public operations
  call guarded entry forms (`two_prod_entry`, `mul_2_1_entry`, ...) proved by reduction to the
  kernels of this page and of Milestone 1, whose listings and statements are unchanged. The
  thirteen objects of the two-limb loops that were open on that day were closed later on
  2026-11-22, with the constructors of a ball vector of two limbs over the program's arrays and
  `Accumulator::from_state`: the loops of two limbs that the headers call are the guarded forms
  `dot_2_entry`, `conv_2_entry`, `axpy_2_entry`, `axpy_2_1_entry`, `bv_scale_2_entry` and
  `bv_make_2_entry`, no factor from the program is left exposed, and the generator refuses one
  (`rules.factor_rule`; the list of pending objects is gone).
- **The interface of the sets gained** `from_bounds` on both types, `Interval::is_finite()`, the
  constructors `from_limbs` from stored limbs, and `ldexp` and `half` of two limbs in constant
  expressions; **`kairn::sequential` is the first argument** wherever it appears; **every
  function on arrays checks the floating-point environment at entry in every build**; the
  version is 0.3.0.
- **The exhaustive tier on emulated formats exists** (the note of this date
  [below](#order-of-implementation)).
- On this tree `gen/kernels/` holds 237 kernels and 51 loops, the fourteen kernels and seven loops
  more being the guarded entry forms, and the audits print the assumptions of 1 563 theorems (194,
  400 and 969). The counts per model above are those of 2026-11-21 and do not include them; an
  entry form has the statements of its core. Of the fourteen kernels, two are stated in the IEEE
  model only (`ball_scale_2_full_entry`, `mul_2_1_full_entry`), three in both models
  (`mul_down_entry`, `mul_up_entry`, `bv_center_entry_2`), eight in the real model with generated
  statements of the IEEE model for finite operands (`two_prod_entry`, `mul_2_1_entry`,
  `acc_mul_entry_1`, `acc_mul_entry_2`, `dot_entry_step_1`, `dot_entry_step_2`,
  `scale_entry_step_2`, `bv_scale_step_2`), and one in the real model only
  (`bv_scale_radius_entry_2`, as the other radius kernels of the ball vectors).

How each section reads: two or three plain sentences on what is guaranteed and why it matters;
the exact statement; the kernel, in the operations of the
[IR](../architecture.md#the-kernel-ir); how it is to be proved and from which lemmas; what is
not claimed.

## In short

- **Rounding down and up without a rounding mode** is one listing per operation: the rounded
  result, the sign of its exact error, one step to the neighbor. Sums are the exact directed
  rounding for all finite operands; products are, except below $2^{2p-1}\eta$ ($2^{-969}$ for
  `double`), where the bound is valid and at most one number of the format wider.
- **`Interval<T, 1>`** returns the tightest interval of `T` for sums and differences, and for
  products outside that range. **`Interval<T, 2>`** returns bounds within about $8u^2$ (sums)
  and $10u^2$ (products) of the exact ones, relative to their magnitude, plus about $2^{-1021}$
  for `double`.
- **One departure from a decision taken at the start matters**: the bound of two limbs is not
  renormalized by `Fast2Sum` as it stands. Its requirement fails when the leading limb is below
  about the smallest normal number. At three bits of precision its result is then not always
  the exact sum of its operands (in every case found the bound stayed valid and was only
  wider); from four bits on no failure was found, but no proved lemma covers those cases. The
  listing orders the two operands first
  ([below](#the-renormalization-and-why-it-is-not-fast2sum)).
- **Two questions of this page were decided on 2026-11-20 and are applied in its listings.** A
  NaN given as a bound of an interval, or of a ball built from an interval, gives the whole
  line and not the empty set of IEEE 1788: a NaN says that something failed upstream, and a
  search must not discard a box for that. (Later the same day the owner gave the same rule to
  the same infinity given as both bounds, and to a NaN radius given to `Ball(c, r)`.) And a sum of two-limb numbers that is exactly zero
  gets the exact zero as its bounds, so that $[0, 0] + [0, 0]$ is $[0, 0]$.
- **Batch kernels** are folds of the proved kernels of Milestone 1 over arrays. One theorem
  covers every order of summation, and it is proved, with the bounds of the sums and dot
  products that follow from it; the bound is exported as a function of $n$ that is itself to
  be a generated, proved kernel. `BallVector` is built on top of them. *As built (2026-11-21):*
  the folds, the maps, the convolutions and the ball vectors, the loops, are generated and proved
  in both models. The bounds `bound_sum_k` and `bound_dot_k` and the kernels of the accumulator
  are generated and proved in the real model; in the IEEE model the accumulator's kernels have
  generated statements for finite operands, proved, `bound_dot_k` a theorem written by hand
  (its values are the real model's when finite), and `bound_sum_k` only the theorems of the two
  executions of a product (the state at the end of the milestone, at the top of this page).
  (Corrected on 2026-11-21: this note first said all of them were proved in both models.)
- **Three things are not machine-checked by design** and are recorded as such: the integer code
  of `rational`, the compositions the headers make of proved kernels where this page says so,
  and the semantics of IEEE 1788, which are a reading: of the text of IEEE Std 1788.1-2017 for
  what that standard defines, and of drafts and public test cases for the four relations that
  only the full standard has ([IEEE 1788](#ieee-1788)). *As built (2026-11-21):* the
  compositions are `ldexp` beyond the powers of two of `T` (from Milestone 1), `axpy` and the
  norm of a `BallVector` ([BallVector](#ballvector)), and what the accumulator's header adds to
  its kernels: the count, its conversion to `T`, and the whole line returned when a mask is false
  ([The accumulator](#the-accumulator)). *Since (2026-11-22):* also the constructors
  `from_limbs` of an interval and of a ball, which pass each stored limb through a proved kernel
  that guards it (the leading limb of `make_2`; a pair through `make_2_limbs`): no kernel states
  "the argument, guarded" by itself.
- **At the end of the milestone** (2026-11-21) every kernel and loop of this page is generated
  and proved but the three named at the top of this page; the statements that the proofs
  changed are marked where they are.

## Decisions adopted and changed

The twelve decisions taken before this page was written are adopted. This table says where the
work changed one, or found a consequence that the decision did not state.

| Decision | State | What changed, or what follows from it |
|---|---|---|
| 1. Directed rounding on one limb | adopted | The operands of a sum are ordered by a kernel of its own, `two_sum_ord`. The underflow range of a product is recognized on the rounded product, and a zero factor on the operands. One lemma is needed beyond Flocq's: the error of a product whose rounding is at least $2^{2p-1}\eta$ is a number of the format. *As built (2026-11-21):* the lemma is proved (`mult_error_format_ge`, `DirectedProd.v`), and holds from a rounded product of $(1 - u)P$ on, so the fallback of [question 17](#open-questions) was not needed |
| 2. `Interval<T, 1>` | adopted, with one departure decided since | A product costs eight steps to a neighbor; in packed code each is about ten integer operations. The semantics differ from IEEE 1788 in the four points that [its section](#ieee-1788) marks. Two were decided by the owner on 2026-11-20: a NaN bound given to the constructor ([question 1](#open-questions)), and the same infinity given as both bounds, give the whole line, where the standard gives the empty set |
| 3. `Interval<T, 2>` | **changed** | `Fast2Sum(z0, RD(z1 - d))` is replaced by `two_sum_ord`: the requirement of `Fast2Sum` does not hold when $\lvert z_0\rvert$ is below about the smallest normal number (and the bound subtracted is not zero). The bound $d$ is the radius of the Milestone 1 ball with radii zero, bit for bit, with one exception settled on 2026-11-20 ([question 2](#open-questions)): in the directed sums it is replaced by zero when the computed sum is zero. As first decided, the sum of two zero intervals was $[-H, H]$; it is now $[0, 0]$. *As built (2026-11-21):* $\mathrm{RD}(z_1 - d)$ is computed as $-\mathrm{RU}(d - z_1)$, the same value, because the generator refuses the negation of a fused result ([below](#bounds-of-two-limbs)) |
| 4. Statements in the IEEE model | adopted | For one limb, "bounded" has an exact condition, not only a sufficient one |
| 5. One enclosure interface | adopted | For `Ball<T, 2>` the tests of membership and the comparisons are *certain*, not exact: they never answer wrongly, and may decline to answer within a few $u^2$ of the boundary. `lower_as` of a `Ball<T, 2>` is a valid bound within two steps of `T`, not the exact rounding. *As built (2026-11-21):* the band where they decline is not claimed, and is wider than a few $u^2$: three or four gaps of `T` at the radius or the distance, besides twice the error bound $e$ ([Certain](#one-enclosure-interface)). **Claimed less than this page asks:** `lower_as` of a `Ball<T, 2>` is a bound on its side within $5u(\lvert c\rvert + r) + 3\eta$ of $c - r$, not within two steps ([Midpoint, radius and the conversions](#midpoint-radius-and-the-conversions)) |
| 6. Three-valued comparisons | adopted | With an empty operand the answer is *unknown*; the relations of IEEE 1788 keep the standard's conventions |
| 7. Batch kernels | adopted; the theorem is proved | The theorem needs less than asked: an error relative to the operands of each addition suffices, so it also covers the fast addition. The exported bound is finite for $n\varepsilon \le \tfrac14$ and not for all $n\varepsilon < 1$, and avoids a division. The proof asked more of the zero state of a fold than this page first did, and gave the dot product of one limb its own statement ([below](#sum-dot-axpy-convolution)) |
| 8. `BallVector` | adopted | The radius of a sum, a difference and a scaling *equals* the largest entrywise `Ball` radius. That of a convolution comes from the theorem of the dot product and is not compared with a ball-by-ball evaluation. A kernel whose operations are exact adds nothing to the radius. There is no empty state. **Claimed less than this page asks** (2026-11-21): the equality is what the listings compute and what the tests find, not a claim ([BallVector](#ballvector)) |
| 9. Public building blocks | adopted | A building block that adds its operands needs the guard of rule R3 once it is public, hence *entry* forms of seven of them. `rmul` and the scalings by a power of two become `constexpr` by a rule of the printer and one lemma, without variant kernels |
| 10. Constants at compile time | adopted | The second limb cannot be "the rounding of what the first left": that pair is not always normalized. The value is fixed uniquely all the same |
| 11. Limbs of another type | adopted; **moved to Milestone 3** on 2026-11-20 | Needs kernels with two formats, which the IR does not have. The decision allowed the move if the work did not fit, and it does not: [its section](#limbs-of-another-type) says why |
| 12. IEEE 1788 | adopted | The test cases of ITF1788 that came from libieeep1788 are under the Apache license and can be used; those from MPFI, FI_LIB and C-XSC are under the LGPL and are not copied |

## Notation and vocabulary

The notation of Milestone 1, and four more symbols.

- $N = \eta/(2u) = 2^{p-1}\eta$ is the smallest normal number: $2^{-1022}$ for `double`,
  $2^{-126}$ for `float`.
- $P = \eta/(2u^2) = 2^{2p-1}\eta$ is the threshold above which the error of a product is a
  number of the format ([`two_prod`](../architecture.md#kernels-of-the-first-wave)):
  $2^{-969}$ for `double`, $2^{-102}$ for `float`.
- $\mathrm{RD}(t)$ and $\mathrm{RU}(t)$ are the largest number of the format not above $t$ and
  the smallest not below it. *In the format with overflow*, which is the sense of every
  IEEE-model statement here, $\mathrm{RD}(t) = -\infty$ when $t < -\Omega$ and
  $\mathrm{RD}(t) = \Omega$ when $t > \Omega$, and symmetrically for $\mathrm{RU}$.
- A *step* is `succ` or `pred`: the next number of the format above or below.

The sign of a zero is never part of a statement, as before.

In the listings, `const 1/2`, `const N` and `const P` stand for `const up(1/2)`,
`const up(eta/(2*u))` and `const up(eta/(2*u^2))`, which are exact, and
`const E`, `const G`, `const H` for the three constants of the ball kernel named next to the
listing. Where two short operations share a line, or a call is written inside another, it is to
save space: a description has one operation per line.

No listing computes with a subnormal constant. The generator's tests forbid it in the hardware
formats, because an operation with a subnormal operand is slow on some processors; it is the
rule that made $H$ a normal number in Milestone 1. Two listings of the first version of this
page added $\eta$ to a radius; they now take a step to the next number instead, which is at
least $\eta$ away ([the ball from an interval](#midpoint-radius-and-the-conversions),
[the scaling of a ball](#scaling-a-ball-by-a-power-of-two)).

*Two more rules of the generator, found with the compilers during the work (2026-11-20,
[decisions log](phase0/decisions.md#decisions-log)), changed listings of this page without
changing a value.* No kernel negates the result of a fused operation, directly or through a
select: Apple clang and GCC 13 fold such a negation into a second fused instruction. So
$\mathrm{RD}(x - e)$, where $e$ is a fused result, is written $-\mathrm{RU}(e - x)$, and a negated
half is its own product, $\mathrm{RN}(-a \cdot \tfrac12)$; rounding to nearest is symmetric, and
the values are those of the first listings. And no value is added to itself: GCC 13 writes
$a + a$ as $a \cdot 2$ and fuses that product into the addition that follows, so a doubling is
`prod(a, const up(2))`. Each listing below that one of the rules changed says so.

*The formats of the statements* (the ruling of 2026-11-21,
[Number formats](../architecture.md#number-formats)). The generated statements of the IEEE model
quantify over the formats of Flocq's `binary_float`: $e_{\max} > p$ and the smallest exponent
$3 - e_{\max} - p$, which `binary64` and `binary32` are. A clause that promises a finite or bounded
result (I5 of an interval kernel, V4 of a ball vector, the `finite_when` of a ball) is claimed in
those formats. The smallest precision named in each section is the `min_precision` of the
description, from which every clause holds, with one exception: V4 of three ball vectors of one
limb holds from precision 2 only ([BallVector](#ballvector)).

### Additions to the claims

The vocabulary of [`gen/claims.json`](../architecture.md#claims) grows as follows. Everything
that exists keeps its meaning.

| Addition | Fields | Meaning |
|---|---|---|
| `neighbor` | `of`, `side`: `up` or `down` | the output is the next number of the format above or below the operand, for every operand, as the [table](#next_up-and-next_down-on-every-input) gives it |
| `rounded`, with two operands, in the extended domain | as before | when an operand is infinite or a NaN, the output is `value` as IEEE 754 defines it on the operands |
| `rounded`, with `when` | `when`: `product_large` | the output is the directed rounding of `value` when the condition holds |
| `bound` | `of`, `side`: `below` or `above`, `steps` | the output is on that side of `value`, and at most `steps` steps of the format beyond its directed rounding; in the extended domain, with an infinite or NaN operand, the output is `value` as IEEE 754 defines it |
| `outward` | `of` (a 2-limb output), `side`, `rel`, `abs` | the output is on that side of `value`, and $\lvert\text{output} - \text{value}\rvert \le \mathrm{rel}\cdot\lvert\text{value}\rvert + \mathrm{abs}$ |
| `interval` (a requirement) | `interval(L, U)` | the two groups are the bounds of a canonical interval ([below](#values-of-an-interval)) |
| `encloses_interval` | `lower`, `upper`, `set`, `intervals`, `tight`, `bounded_when` | statements I1 to I5 of [Interval kernels](#interval-kernels): `set` is an expression over interval names, `intervals` gives each name its bounds, `tight` is `rounded` (with optional `steps` and `when`) or a pair `rel`, `abs`, and `bounded_when` is a list of conditions. *As built:* `tight` is `exact`, `rounded`, or `outward` with `rel`, `abs` and an `exact_when` per side; `bounded_exactly` makes I5 an equivalence; `zero_factor` adds I6, $[0, 0]$ times a nonempty interval is $[0, 0]$ |
| `makes_interval` | `lower`, `upper`, `from` | the output is canonical: the whole line when a given bound is a NaN or when both given bounds are the same infinity; otherwise the empty set when the bounds are reversed; otherwise the interval of the given bounds |
| `certain` | `of` (a mask), `rel`, `args`, `exact_when` | when the mask is true the relation holds between the exact values; it is true whenever the relation holds and the condition `exact_when` does (always, when the condition is absent). *As built:* the sets are named by `intervals` or `balls`; `exact` (always exact) and `exact_when` (exact for finite operands under the conditions) are optional, and without either the mask may be false although the relation holds; on the empty set and the whole line the mask is always exact |
| `trit` | `yes`, `no` (masks), `rel`, `sets` | `yes` implies that the relation holds for every member of the sets, `no` that it fails for every member; never both. *As built:* `rel`, `args`, `intervals` or `balls`, and `exact` or `exact_when` as for `certain` |
| `exact_when` on `encloses` | a list of conditions, each `zero_or_abs_gt(EXPR, K)` or `zero_or_abs_ge(EXPR, K)`: EXPR is zero, or exceeds $K$ (or is at least $K$) in magnitude. In EXPR, `NAME[I]` is limb I of an input | when every condition holds, the output ball is exactly the set: besides containing it, every number within the radius of the center is a value of the set. This reverse inclusion is how the generator states the exactness of the [scalings of a ball](#scaling-a-ball-by-a-power-of-two). For `ball_mul_pow2_2` the conditions are written limb by limb, each limb times $c$ zero or above $N$; for a normalized center that is "the center is zero or its last nonzero limb times $c$ is above $N$" |
| `exact_when` on `error` | the same conditions | the output equals `value` when every condition holds. The vocabulary has it and no kernel uses it yet: `mul_pow2_2` keeps the hand-written `mul_pow2_2_exact`, since the field would change the generated statement that its theorem proves. *As built:* the steps of the scaling of a ball vector, `bv_mul_pow2_step_k`, use it, with `exact_flag`, a mask output true exactly when the conditions hold; `mul_pow2_2` keeps its statement |
| `exact_when` on `outward`, and on the pair `rel`, `abs` of `tight` | a condition of one more kind, `zero(EXPR)`: $\mathrm{EXPR} = 0$ | the output is `value` itself when the condition holds. Its one use: a directed sum of two limbs whose exact value is zero is zero, and so is a bound of an interval sum |
| a condition `{"abs_le": EXPR, "omega": true}` | | $\lvert\mathrm{EXPR}\rvert \le \Omega$ |
| expressions of constants | `rel`, `abs` | the language of `const up(EXPR)`: `u`, `eta`, integers, `unit(K)`, `tiny(K)`, the four operations and integer powers, and now `up( )` inside an expression, so that a bound can name a constant as the format rounds it |
| `format` (a requirement) | `format(half)` | the statement is for formats that contain the number $\tfrac12$ ($\eta \le \tfrac12$); every format of the shape of `binary64` does |
| a fold | [below](#folds-the-extension-of-the-ir) | a step kernel applied along arrays, in a declared order |

`outward` needs constants "as the format rounds them" because a bound such as
$2(1+u)^3\,G\,E$ uses the constants $E$ and $G$ of a ball kernel, which are expressions rounded
up; in a format of three or four bits they are far from their expressions, and a claim written
with the expressions alone would be false there.

**Added during the work** (to 2026-11-21). The kernels as they were written needed more than the
table above; each is defined in [Claims of Milestone 2](../architecture.md#claims-of-milestone-2)
and the sections after it, which are the meaning a reader relies on.

| Addition | For | Meaning, in short |
|---|---|---|
| `not_nan`, `count`, `at_most`, `power_of_two` of a scalar (requirements) | the operands of `mul_dir_1` and `mul_ext_2_2`; a number of terms; `conv_radius`; the scaling of a ball vector | not a NaN; $0$ or at least $1$; at most an integer; a positive power of two of the format |
| `ball_vector` (a requirement) | the ball vectors | an array and a radius that are a canonical `BallVector` |
| `zero_factor`, a field of `bound`, `rounded`, `outward` | `mul_dir_1`, `mul_ext_2_2` | a zero operand gives a zero, an infinite other operand included |
| `set_bound` | `ball_lower_as_k`, `ball_upper_as_k` | a bound of a set on its side, optionally its rounding |
| `makes_ball` from an interval, with `midpoint_when`, `rel`, `abs`, `smallest_radius` | `ball_from_interval_k` | the cases of the constructor of an interval, then a ball that contains the interval |
| `interval_set`, `ball_set` | the hull and the intersection | exact for intervals; for balls, containment and the operands returned as they are |
| `ball_of_interval`, `interval_of_ball` | the midpoint and radius, the conversions | [Midpoint, radius and the conversions](#midpoint-radius-and-the-conversions) |
| `splits`, `ball_splits` | `split` | two parts that cover the operand |
| `error` of form `T`, `rounded` with `value`, `holds`, `upper` with `value`, `if`, `unless`, `exact_when` | the steps of the dot products, the accumulator, the bounds as functions of $n$, the radius kernels | an error relative to the terms; a rounding of a value of its own; a relation under a mask; an upper bound of an expression |
| `maximum`, `finite_or_nan` (with `if`, `steps`, `if_all`, `nonneg`) | the folds of maxima and the finishes | the larger of two values; the flag and the canonical NaN |
| `fold_error`, `entries`, `coefficients`, `upper` over `max` | the folds, the maps, the convolutions, `norm_upper_k` | the bound of a fold by its height; each element written within its step's claims |
| `encloses_entries` (`finite_when`, `radii_when`, `finite_from`, `exact_when`), `encloses_coefficients` (`count_when`), `makes_ball_vector` | the ball vectors | V1 to V4 of [BallVector](#ballvector) |

## Building blocks on T

These are the functions on plain `T` that the rest is made of, and that a program may call for
its own exactness tests and its own radius arithmetic. Two things change for the ones that
already exist: they become public, and the ones that a program uses for radii work in constant
expressions and give the same bits there as at run time.

| Public function | Kernel | Statement | `constexpr` | Rounds |
|---|---|---|---|---|
| `two_sum(a, b)` | `two_sum_entry` | $s = \mathrm{RN}(a + b)$, $s + e = a + b$ | yes | yes |
| `fast_two_sum(a, b)` | `fast_two_sum_entry` | the same, and $(s, e)$ normalized; requires $\lvert a\rvert \ge \lvert b\rvert$ | yes | yes |
| `two_prod(a, b)` | `two_prod` | $p = \mathrm{RN}(ab)$, $\lvert p + e - ab\rvert \le \tfrac12\eta$, exact when $ab = 0$ or $\lvert ab\rvert \ge P$ | yes (Dekker's product, with $\tfrac{13}{8}\eta$ for $\tfrac12\eta$) | yes |
| `next_up(a)`, `next_down(a)` | `next_up`, `next_down` | the neighbors, on every input ([table](#next_up-and-next_down-on-every-input)) | yes | no |
| `radd(a, b)` | `radd_entry` | for $a, b \ge 0$: $r \ge a + b$, at most $\tfrac32$ gaps above | yes | yes |
| `rmul(a, b)` | `rmul` | for $a, b \ge 0$: $r \ge ab$, at most $\tfrac32$ gaps above | **new** | yes |
| `add_down`, `add_up`, `sub_down`, `sub_up` | `add_down_entry`, ... | $\mathrm{RD}$ or $\mathrm{RU}$ of the exact result, for all finite operands | yes | yes |
| `mul_down`, `mul_up` | `mul_down_1`, `mul_up_1` | a bound on the right side; the exact rounding when $ab = 0$ or $\lvert ab\rvert \ge P$, at most one step beyond otherwise | not yet | yes |
| `abs_upper(x)`, `to_down(x)`, `to_up(x)`, `to_nearest(x)` | Milestone 1 | the exact rounding of a 2-limb $x$ to `T` | yes (today) | no |

"Rounds" says whether the result depends on the rounding mode; it is the subject of
[Functions that do not round](#functions-that-do-not-round). `mul_down` and `mul_up` contain
`two_prod`, whose variant for constant evaluation is Dekker's product. Below $P$ the error term
of that variant is not the one of the FMA: it is within $\tfrac{13}{8}\eta$ of the exact error
and can have the other sign, and the listings below trust the sign of a nonzero error term. So
`mul_down_1` and `mul_up_1` are stated for the FMA only, the generator must not evaluate them
through the variant of `two_prod`, and their constant evaluation is left for the milestone that
makes the two-limb products `constexpr`
([deviation 14](phase0/decisions.md#deviations-from-the-brief-flagged)).

**Outside the domain.** None of these functions traps or has undefined behavior, on any values
of `T`. What a statement does not cover is this:

| Function | Outside its domain |
|---|---|
| `two_sum` | $s$ is the sum of IEEE 754 in every case. $s + e = a + b$ needs a finite $s$ and $\lvert b\rvert < \Omega$: with $b = \pm\Omega$ the error term can be a NaN although $s$ is finite ([Milestone 1](milestone1.md#what-is-proved-about-an-arithmetic-kernel)). An infinite or NaN operand gives a NaN error term |
| `fast_two_sum` with $\lvert a\rvert < \lvert b\rvert$ | $s$ is still $\mathrm{RN}(a + b)$; $e$ is a number of the format, and $s + e$ need not be $a + b$ ([an example](#the-renormalization-and-why-it-is-not-fast2sum)). A debug build checks the requirement |
| `two_prod` | below $P$ the error term is rounded, as stated; a product that overflows gives $p = \pm\infty$ and the opposite infinity as $e$ |
| `radd`, `rmul` with a negative operand | the result is still not below the exact value; it can exceed it by 2 gaps instead of $\tfrac32$ (measured in Milestone 1, not claimed) |
| the directed sums and products, `next_up`, `next_down` | nothing is outside: the tables below cover infinities and NaN |

A weighted norm, such as the largest $\lvert m_i\rvert / s_i$ of a polynomial with scaled
coefficients, is not a kernel of Kairn. It is built from two entries of this table:
`abs_upper(x)`, an upper bound in `T` of $\lvert x\rvert$, and `rmul`, an upper bound of a
product of two such bounds. Both are `constexpr`.

### Values that enter from the program

A building block that is public is an *entry* kernel
([rule R3](../architecture.md#the-kernel-ir)): the program may pass it a product, and a
contracting compiler may then fuse that product into the first addition of the block. For
`two_sum(a * b, c)` this is not a loss of accuracy but a wrong result: the error term is computed
from a sum that no longer is $\mathrm{RN}(a + b)$. So the blocks that *add* an operand guard it,
in a kernel of their own, and the blocks that only multiply or compare their operands are entry
kernels as they are.

```
two_sum_entry(a, b) -> (s, e)        fast_two_sum_entry, radd_entry, add_down_entry,
  ga     = guard(a)                  add_up_entry, sub_down_entry, sub_up_entry: likewise,
  gb     = guard(b)                  both operands guarded, then the kernel of the same name
  (s, e) = two_sum(ga, gb)
```

`two_prod`, `rmul`, `mul_down_1`, `mul_up_1`, `next_up` and `next_down` need no guard: their
operands are factors of a product, operands of a comparison, or bit patterns. Inside Kairn the
unguarded kernels are called, as before.

*Statement.* That of the kernel called, since `guard(a)` has the value of `a`
([Milestone 1](milestone1.md#values-that-enter-from-the-program)). *Cost:* two additions.
*Not claimed:* the sign of a zero result, which the guard can change.

### next_up and next_down on every input

`next_up(a)` is the IR's `succ` and `next_down(a)` its `pred`: `nextUp` and `nextDown` of
IEEE 754, computed on the bit pattern, without a floating-point operation. They are written
out for every input because a program that has its own `nextUp` may have defined it otherwise
for negative numbers and for $-\infty$.

| `a` | `next_up(a)` | `next_down(a)` |
|---|---|---|
| a NaN | a NaN | a NaN |
| $+\infty$ | $+\infty$ | $\Omega$ |
| $\Omega$ | $+\infty$ | the number before $\Omega$ |
| positive, finite | the next number, away from zero | the previous number, toward zero |
| $\eta$ (the smallest positive number) | $2\eta$ | $+0$ |
| $+0$, $-0$ | $\eta$ | $-\eta$ |
| $-\eta$ | $-0$ | $-2\eta$ |
| negative, finite | the next number, *toward zero* | the previous number, away from zero |
| $-\Omega$ | the number after $-\Omega$ | $-\infty$ |
| $-\infty$ | $-\Omega$ | $-\infty$ |

Subnormal numbers are stepped like the others: below $2N$ every step is $\eta$. The rows where
another definition is most likely to differ are the negative ones: `next_up` of a negative
number moves *toward* zero (it is the next number in the order of the real line, not the next
in magnitude), and `next_up` of $-\infty$ is the finite number $-\Omega$, not $-\infty$. A step
that arrives at zero gives the zero of the sign it came from; as everywhere, that sign is not
part of the statement.

*Proof.* Flocq's `Bsucc_correct` and `Bpred_correct`, as Milestone 1 uses them for `to_up_2`
(`succ_finite`, `pred_finite`, `succ_pinf` in `IeeeOps.v`). *Checked:* `scaling.py`, every
value of four formats.

### Rounding a sum down and up

For any two finite numbers, `add_down_1` returns the largest number of the format that is at
most their exact sum, and `add_up_1` the smallest that is at least it. These are what a rounding
mode would give, obtained in round-to-nearest, and they are exact in every case: there is no
range of operands where the result is only "a valid bound".

```
two_sum_ord(a, b) -> (s, e)          add_down_1(a, b) -> r            add_up_1(a, b) -> r
  aa     = abs(a)                      (s, e) = two_sum_ord(a, b)       (s, e) = two_sum_ord(a, b)
  ab     = abs(b)                      n      = lt(e, 0)                n      = lt(0, e)
  m      = lt(aa, ab)                  p      = pred(s)                 q      = succ(s)
  h      = select(m, b, a)             r      = select(n, p, s)         r      = select(n, q, s)
  l      = select(m, a, b)
  (s, e) = fast_two_sum(h, l)        sub_down_1(a, b), sub_up_1(a, b): neg(b), then the sum
```

`two_sum_ord` is `Fast2Sum` on the operands ordered by magnitude
([Dekker's algorithm with its comparison](phase0/references.md#bgm17), the comparison as two
selects). The ordering is the reason it exists: `two_sum` computes an error term that is a NaN
when its second operand is $\pm\Omega$ although the sum is finite, the tests `e < 0` and `0 < e`
are then both false, and the "bound" returned is the rounded sum, which can be on the wrong
side. This is the decision of the
[log of 2026-11-18](phase0/decisions.md#decisions-log). Measured on every pair of operands of
nine small formats: with `two_sum` the bound is on the wrong side for 2 pairs at three bits of
precision, 6 at four and 14 at five; with `two_sum_ord`, never (`directed_1.py`).

**Statement in the real model** (no overflow), for numbers $a$, $b$ of the format, from $p = 2$.

- `two_sum_ord`: $s = \mathrm{RN}(a + b)$, $s + e = a + b$ exactly, and $(s, e)$ is normalized.
  No requirement.
- `add_down_1`: $r = \mathrm{RD}(a + b)$. `add_up_1`: $r = \mathrm{RU}(a + b)$. Likewise the
  differences. *The sign of the computed error is the sign of the exact error in every case*,
  because the computed error is the exact error.

**Statement in the IEEE model**, for any two values of `T`.

| Operands | `two_sum_ord` | `add_down_1` | `add_up_1` |
|---|---|---|---|
| finite, $\lvert\mathrm{RN}(a + b)\rvert \le \Omega$ | as in the real model; $e$ is finite | $\mathrm{RD}(a + b)$ | $\mathrm{RU}(a + b)$ |
| finite, the rounded sum overflows upward | $(+\infty, -\infty)$ | $\Omega$ | $+\infty$ |
| finite, the rounded sum overflows downward | $(-\infty, +\infty)$ | $-\infty$ | $-\Omega$ |
| one infinite, or two equal infinities | (that infinity, NaN) | that infinity | that infinity |
| $+\infty$ and $-\infty$, or a NaN | (NaN, NaN) | NaN | NaN |

The second and third rows are again the directed rounding in the format with overflow, so the
one sentence "the output is `value` rounded down" covers the first three rows. No fix-up is
needed: at an overflow the error term is the infinity of the *opposite* sign, which is exactly
what makes the test choose the right neighbor.

*What is a claim in this table.* The two columns of the directed sums are claims on every row:
the generator states them over extended real numbers, the output being the sum of the
operands, as IEEE 754 defines it, rounded down or up in the format with overflow. The column of
`two_sum_ord` is what the listing computes, and only its first row is a claim. The vocabulary
of the claims has no word for a pair that is not canonical, as $(+\infty, -\infty)$ and
(an infinity, NaN) are, so in the IEEE model `two_sum_ord` has the statement of a finite core,
like `fast_two_sum`: finite operands and a finite sum give a finite error term and the claims
of the real model. The proofs of the directed sums use the other rows as facts about the
listing, not as a statement of the kernel.

*Proof.* Real model: `fast_two_sum_correct` after a case split on the select, which gives its
requirement $\lvert h\rvert \ge \lvert l\rvert$; then, with $x = a + b$: if $e < 0$ then $s > x$,
so $s = \mathrm{RU}(x)$ and $x$ is not a number of the format, and
$\mathrm{pred}(\mathrm{RU}(x)) = \mathrm{RD}(x)$ (Flocq's `pred_UP_eq_DN`); otherwise $s \le x$
and a rounding to nearest that is at most $x$ is $\mathrm{RD}(x)$. This is the argument of
`to_down_2_eq` in `Convert.v`. IEEE model: `fast_two_sum_ieee_correct` (its error term is finite
whenever its sum is), `succ_finite` and `pred_finite`, and the three non-finite rows by cases on
the constructors, as in `IeeeExt.v`. *Smallest precision:* 2. *Risk: low*; the lemmas exist and
the listing is short.

*Not claimed:* the sign of a zero result ($a + (-a)$ rounded down is $-0$ under IEEE 754's
downward mode and $+0$ here).

### Rounding a product down and up

`mul_down_1` returns a number that is at most the exact product, and `mul_up_1` one that is at
least it; for all finite operands, always. Away from the underflow range, and for a product
that is exactly zero, it is the exact directed rounding. In the underflow range it can be one
number of the format wider than necessary, because there the error of a product is not always a
number of the format and its computed value can be zero when the true one is not.

```
mul_down_1(a, b) -> r                          mul_up_1(a, b) -> r
  (p, e) = two_prod(a, b)                        (p, e) = two_prod(a, b)
  ap     = abs(p)                                ap     = abs(p)
  bd     = lt(ap, const P)       below P         bd     = lt(ap, const P)
  ez     = eq(e, 0)                              ez     = eq(e, 0)
  un     = and(bd, ez)           undecided       un     = and(bd, ez)
  n      = lt(e, 0)                              n      = lt(0, e)
  sd     = or(n, un)                             su     = or(n, un)
  pp     = pred(p)                               sp     = succ(p)
  d      = select(sd, pp, p)                     v      = select(su, sp, p)
  za     = eq(a, 0)                              za     = eq(a, 0)
  zb     = eq(b, 0)                              zb     = eq(b, 0)
  zz     = or(za, zb)            a zero factor   zz     = or(za, zb)
  r      = select(zz, p, d)                      r      = select(zz, p, v)
```

`const P` is `const up(eta/(2*u^2))`, exact. The listing steps outward in two cases: the
computed error has the sign that says so, or the product is below $P$ and the computed error is
zero, which below $P$ proves nothing. A zero factor is recognized on the operands, not on the
product: $p = 0$ and $e = 0$ also come out of a nonzero product of at most $\tfrac12\eta$.

**When the sign of the computed error is the sign of the exact error.** Write
$\delta = ab - p$ for the exact error and $e = \mathrm{RN}(\delta)$ for the computed one
(`two_prod`'s second line is one rounding of $ab - p$). Rounding is monotone and
$\mathrm{RN}(0) = 0$, so *$e$ is zero or has the sign of $\delta$*, for all finite operands.
The two signs differ in exactly one situation: $e = 0$ and $\delta \ne 0$, which happens exactly
when $0 < \lvert\delta\rvert \le \tfrac12\eta$. That requires $ab$ not to be a multiple of
$\eta$, hence $0 < \lvert ab\rvert < P$. So the sign is right whenever $ab = 0$ or
$\lvert ab\rvert \ge P$, and whenever $e \ne 0$.

**Statement in the real model**, for numbers $a$, $b$ of the format, from $p = 2$.

- $\mathrm{mul\_down\_1}(a, b) \le ab \le \mathrm{mul\_up\_1}(a, b)$.
- If $ab = 0$ or $\lvert ab\rvert \ge P$: $\mathrm{mul\_down\_1}(a, b) = \mathrm{RD}(ab)$ and
  $\mathrm{mul\_up\_1}(a, b) = \mathrm{RU}(ab)$.
- Otherwise the results are $\mathrm{RD}(ab)$ or the number before it, and $\mathrm{RU}(ab)$ or
  the number after it.

**Statement in the IEEE model.** For finite operands the same, in the format with overflow: a
product that overflows upward gives $\Omega$ and $+\infty$, one that overflows downward
$-\infty$ and $-\Omega$ (the error term is again the opposite infinity). For an infinite or NaN
operand the result is the product of IEEE 754: the infinity of the product's sign, and a NaN for
$0 \cdot \infty$ and for a NaN operand.

*How wide the range is, measured.* In the seven formats of the shape of `binary64` of
`directed_1.py`, 31 to 49% of all pairs of operands have a nonzero product below $P$ (small
formats have few exponents), and of those 79 to 84% are one step wider than the exact rounding
at two bits of precision, 61 to 62% at three, 50 to 51% at four and 39% at five. Many are
products that are exact: below $P$ an exact product and an inexact one whose error rounds to
zero cannot be told apart by this listing. How low could the threshold be? The products whose
computed error is zero although the exact one is not have a rounded product of at most
$(1 - 2u)P$, in every format of the run and by the argument of the proof below; so the test
could stop one number of the format before $P$, and no lower. The listing keeps $P$, the
threshold of `two_prod`'s own statement. For `double` the range is below $2^{-969}$.

*Proof.* From the three facts of `two_prod_exact` (`EFT.v`): $p = \mathrm{RN}(ab)$, the defect
$\lvert p + e - ab\rvert \le \tfrac12\eta$, and exactness above $P$. The monotonicity of
rounding gives the sign statement (`round_le`, `round_0`). One lemma is new: *if
$\lvert\mathrm{RN}(ab)\rvert \ge P$ then $\mathrm{RN}(ab) - ab$ is a number of the format.*
Flocq's `mult_error_FLT` has it for $\lvert ab\rvert \ge P$; the case of a product just below
$P$ that rounds up to $P$ needs the exponents: the canonical exponents of $a$ and $b$ then sum
to at least $q_{\min}$ (were the sum $q_{\min} - 1$ or less, the product would be at most
$(1 - u)^2 P$, which rounds to at most $(1 - 2u)P$), so $ab$ is a multiple of $\eta$, and Kairn's
`format_multiple` and `FLX_multiple` (`Format.v`) conclude. IEEE model: `two_prod_ieee_correct`
(its error term is finite whenever its product is) and cases on the constructors. *Smallest
precision:* 2. *Risk: medium*, for the new lemma. Should it resist, the test `lt(ap, P)` becomes
`le(ap, P)`: the statement then says "$\lvert ab\rvert > P$" and needs Flocq's lemma only.

*As built (2026-11-21):* the listings are those above, proved in both models (`DirectedProd.v`,
`IeeeDirectedProd.v`). The new lemma holds for every rounding of a product that reaches $P$
(`mult_error_format_ge`), and for the rounding to nearest from $(1 - u)P$ on
(`mult_error_format_pred`), so the fallback was not needed. The proof gives more than the claim:
the two results are the exact roundings also when $\lvert\mathrm{RN}(ab)\rvert \ge P$, a product
just below $P$ that rounds to $P$ included (`mul_down_1_facts`, `mul_up_1_facts`); the claim,
`rounded` with `when=product_large`, keeps the condition on the exact product, as stated above.

*Not claimed:* the exact rounding below $P$. It can be had by rescaling, as the `kv` library
does ([kv](phase0/references.md#kv)); see [question 6](#open-questions).

### The two executions of a product

The radius helpers must work in constant expressions, and give there the same bits as at run
time, so that a program can compute a table of radii at compile time and compare it with what a
device computes. `rmul` does not today, because its product is an FMA, which C++20 cannot
evaluate at compile time. No new kernel and no new real-model proof is needed to change that.

A product `prod(a, b)` has two executions: `fma(a, b, +0)` at run time, and the plain `a * b` in
constant evaluation, where nothing is contracted. As real numbers both are $\mathrm{RN}(ab)$, so
*the formal model of the real numbers is the same definition for both*, and every real-model
theorem holds for both without a word changed. As IEEE values they differ in one case only: when
the product is *exactly* zero and its sign negative, `a * b` is $-0$ and `fma(a, b, +0)` is
$(-0) + (+0) = +0$. A product that underflows to zero is the same in both (the exact sum
$ab + 0$ is not zero, so the result takes the sign of $ab$), and so are infinities; which NaN is
returned is unspecified in both.

- **`rmul(a, b)` is `succ(prod(a, b))`**, and `succ` of either zero is $\eta$. So the two
  executions give the same bits whenever the product is not a NaN (a NaN operand, or
  $0 \cdot \infty$, which is not a constant expression anyway), inside and outside the domain
  of the statement. *Checked:* `scaling.py`, every pair of values of four formats, signed
  zeros and infinities included: the two products differ on 38 to 286 pairs, all of them exact
  zeros of different signs, and `rmul` differs on none.
- **`mul_pow2_2` and the exact scaling of a ball** ([below](#scaling-a-ball-by-a-power-of-two))
  contain no fused operation but `prod`. Their two executions give the same values; a limb that
  is zero can differ in sign.
- **The kernels that the rule makes `constexpr`**, now that the generator has it: `rmul`,
  `mul_1_1`, `split`, `two_prod_dekker`, `mul_pow2_2`, `mul_pow2_2_full`, and the four scalings
  of a ball, `ball_mul_pow2_k` and their full forms. *As built (2026-11-21), also:* the bounds
  as functions of $n$, `bound_sum_k` and `bound_dot_k`; the steps of maps whose only products
  are `prod` (`scale_step_1`, `axpy_step_1`, `axpy_entry_step_1`, `mul_pow2_step_k`); the
  kernels that halve with `prod` or `mul_pow2_2`, `interval_mid_rad_1`, `interval_to_ball_1`,
  `interval_split_1`, `interval_split_2`, `ball_from_interval_1`, `ball_from_interval_2`,
  `ball_hull_1`, `ball_intersection_1`; and the step and the radius of the scaling of a ball
  vector, `bv_mul_pow2_step_k` and `bv_mul_pow2_radius`. All give the same values in both
  executions, and `rmul` the same bits. `mul_1_1`, whose result *is* the product, and
  `two_prod_dekker`, whose leading limb is, can differ in the sign of a zero, as the scalings
  named above can. The generator's tests check the same bits, or the same values for the
  kernels whose outputs can be an exact zero product.
- **What it needs.** From the generator: a kernel whose only fused operations are `prod` is
  `constexpr`, and prints each `prod` as `a * b` under `__builtin_is_constant_evaluated()`, as it
  already does inside a constant-evaluation variant. From the proofs: one lemma in the IEEE
  model, *the plain product and the FMA with a zero addend are equal as extended real numbers,
  and equal as values unless the product is an exact zero*, and one remark, that no operation
  of the IR distinguishes the two zeros in its value (the IR has no division and no copy of a
  sign). The IEEE-model statements are about values, in which the two zeros are the same, so
  they hold of both executions; the one exception in their wording is a fix-up that returns its
  own literal $+0$ (`mul_pow2_2_full`), which no product reaches. As proved
  (`IeeeTwoExecutions.v`, `IeeeProduct.v`): for each kernel that the rule makes `constexpr`, the
  listing with plain products returns outputs of the same value as the generated model on all
  operands, for every choice of NaN; that the compiled constant evaluation is that listing is
  what the generator's tests compare. **Claimed less than this page asks** (2026-11-21): the
  proof covers the eight kernels of the rule that are more than one product and existed when it
  was written (`split`, `two_prod_dekker`, `mul_pow2_2`, `mul_pow2_2_full`, `ball_mul_pow2_k`
  and their full forms); for the kernels the rule made `constexpr` since, named above, the two
  executions are compared by the generator's tests only (`test_interp.py`,
  `TwoExecutionsOfAProduct`). (That was the state when this note was written; the two executions
  are proved since for every such kernel, thirty of this rule among 63: see the state below.)
  This is a lemma and a printer rule, not the "variant kernels with proofs of their
  own" of [deviation 14](phase0/decisions.md#deviations-from-the-brief-flagged); those remain
  necessary for every kernel with an FMA whose addend is not zero: `two_prod` has one, and the
  two-limb products and the radius of a `Ball` operation need theirs.
- `next_up`, `next_down` and `radd` are `constexpr` today, with the same bits, which the
  generator's tests assert for every kernel without a fused operation.

**State on 2026-11-21.** Proved now, in the IEEE model, for every kernel whose C++ computes an
operation otherwise in constant evaluation than at run time, 63 kernels: the thirty that the rule
makes `constexpr` (the ten named above, the bound kernels of the folds, the steps of `axpy` and of
the scalings, and the conversions of intervals and balls that halve with `prod`), and 33 that are
`constexpr` without any product but guard an operand or fix up a non-finite result (the entry
kernels and steps, the constructors of `Expansion`, `Ball` and `Interval`, the sums and
differences of a pair and a `T`, and the full sums and differences): on every operand, finite,
infinite or NaN, and for every choice of NaN in each execution, the listing as constant evaluation
runs it and the generated model of run time return outputs of the same value and the same masks,
with no hypothesis (`IeeeTwoExecutions.v`, one theorem `K_two_executions` per kernel). The model
of constant evaluation covers the three operations whose C++ differs there, not the product
alone: the plain product; the guard, which returns its operand where run time adds $+0$; and
`times_inf`, which compares instead of multiplying (`times_inf_ce`). `IeeeWith.v` takes the three
as arguments and defines their forms of constant evaluation from the C++, and each is proved to
give the value of its form of run time on every operand. Each theorem has as its type a statement
the generator prints, `K_two_executions_spec`, which the generated audit checks, so that a kernel
whose C++ comes to dispatch without its theorem fails the proofs build: no kernel `constexpr`
without a variant is left with a difference and without a theorem. Still resting on the generator
and its tests rather than on a proof: that the compiled C++ is the listing (one listing prints
both), and that the compiler evaluates constant expressions as IEEE 754 does. The exception is
`two_prod`, `constexpr` through its variant: constant evaluation runs Dekker's product
(`two_prod_dekker`), another algorithm, which gives the values of the run-time form only when no
operation of it overflows and the product is not below $2^{2p-1}\eta$; below that threshold its
error term is another, within $\tfrac{13}{8}\eta$ instead of $\eta/2$, and where a partial
product overflows Clang computed an infinite error term at compile time (GCC refused the
program).

*As built (2026-11-21), the overflow.* `kairn::two_prod` is not a constant expression on finite
operands where an operation of Dekker's product overflows: after the kernel, in constant
evaluation only, finite operands with an error term that is not finite reach a function that is
not `constexpr`, so the program does not compile with any compiler, instead of getting at compile
time an infinite error term where run time gives a finite one. A variable of static storage
duration that is not `constexpr` is then initialized at run time, with the run-time value. It is
a test of bits after the kernel; no arithmetic is added and the run-time code is unchanged. A
sufficient condition for a constant expression: $\lvert a\rvert, \lvert b\rvert \le 2^{996}$
and $\lvert ab\rvert \le 2^{1023}$ ($2^{115}$ and $2^{127}$ for `float`). Where it is one and
the product is zero or at least $2^{2p-1}\eta$ in magnitude, the values are those of run time
(`two_prod_two_executions_exact`). The documentation had said that the two executions give the
same values; it now says this
([the decisions log](phase0/decisions.md#decisions-log), 2026-11-21).

*Risk: low.*

### Functions that do not round

A program that runs part of its code under a directed rounding mode switches to round-to-nearest
around Kairn, and a debug build of Kairn checks the mode before every operation. A function whose
result cannot depend on the mode needs neither. These are the ones:

| Functions | Why the mode cannot matter |
|---|---|
| `next_up`, `next_down` | integer operations on the bit pattern |
| `neg`, `abs` of a number; negation of an `Interval` or a `Ball` | a sign bit |
| `<`, `<=`, `==` and the other comparisons of numbers of one and two limbs, `sign`, `isfinite` | comparisons of limbs and tests of bit patterns |
| `to_nearest`, `to_down`, `to_up`, `abs_upper` of a 2-limb number | a limb, or a comparison, a step and a select |
| `lower`, `upper`, `lower_as`, `upper_as` of an `Interval` | stored bounds, or the row above |
| `center`, `radius` of a `Ball`; `midpoint` of a `Ball` | stored values |
| `is_empty`, `is_whole`, `is_finite` (`is_entire` in the first version: below) | comparisons |
| `hull`, `intersection`, `contains`, the comparisons and the relations of 1788, on `Interval` | comparisons of bounds and selects |
| `certainly_positive`, `certainly_negative`, `certainly_zero` on `Interval` and on `Ball` | comparisons (for a ball, of the radius with the center) |
| `traits<X>::add` and the other constants | data |

And these *look* as if they did not round, and do:

| Function | What it computes |
|---|---|
| `is_normalized(x)`, and the check of a canonical operand in a debug build | an addition, compared with the leading limb: under a directed mode it accepts and refuses other pairs |
| a constructor from a `T` or from a number of one limb (`Expansion<T, 2>(a)`, `Ball(c, r)`, `Interval(lo, hi)`) | the guard, `a + 0`. Its value is `a` in every mode, so the object is the same number; only the sign of a zero depends on the mode. It may be exempt from the check, with that remark |
| `contains`, the comparisons, `hull`, `intersection`, `split` on a `Ball` | bounds $c \pm r$, computed |
| `midpoint`, `radius`, `split` of an `Interval`; every conversion between `Interval` and `Ball` | sums and halvings |
| `traits<X>::sum(n)`, `dot(n)` with a run-time $n$ | products and sums ([below](#the-bound-as-a-function-of-n)) |
| `rational(num, den)` | nothing: integer arithmetic only. It is exempt |

*Proposed:* the debug build's check stays on every function of the second table but the
constructors and `rational`, and is removed from the functions of the first. No statement
depends on this; it is a property of the headers, tested by running each exempt function under
the four rounding modes and comparing bits.

*Decided on 2026-11-20, with three differences*
([decisions log](phase0/decisions.md#decisions-log)): the exempt functions keep the check of
flush to zero, which changes a comparison of a subnormal number, and check their operands only
under rounding to nearest where that check itself rounds; `is_normalized` of two limbs, which
rounds, gains a check; and the constructors of `Ball<T, 2>` from a two-limb center keep theirs.
The tests hold a table of 80 public functions, each marked as rounding or not. *The name of the
predicate of the whole line* is `is_whole` on both types, the name `Ball` has had since
Milestone 1 (the ruling of 2026-11-21); the first version of this page wrote `is_entire`
for both, and the kernels of `Interval` keep the name `interval_entire_k`.

*As built (2026-11-22).* The table of the tests now holds 234 public functions (175 that round, 46
that do not, 13 that check nothing). Three things changed since the decision. The functions on
arrays and the operations on whole ball vectors check the environment at entry in every build, not
only in a debug build ([the accumulator and the batch entries](#batch-kernels)); those that
compute no sum, `norm_upper` and the negation of a ball vector, leave the rounding mode out. The
constructor of a ball vector of one limb lost its exemption: with clang-cl, under rounding
downward, it returned the whole space for finite centers, its radius being a zero whose sign
depends on the mode ([decisions log](phase0/decisions.md#decisions-log), 2026-11-22). And
`from_limbs` of a set checks the mode for every number of limbs. The other constructors of one limb
are still exempt on the argument of the second table ("only the sign of a zero depends on the
mode"); after the finding with clang-cl that argument needs a second look for each of them, which
is an open issue of the milestone's report.

## Interval kernels

An interval is a set of real numbers given by two bounds. Every operation returns an interval
that contains the exact result for every choice of members of its operands, including operands
that reach to infinity, and returns the empty set exactly when an operand is empty. Unlike a
number, an interval has infinite bounds as ordinary values, so its kernels are stated in the
IEEE model from the start: there is no "finite core" at the level of an interval, only inside
it.

### Values of an interval

`Interval<T, k>` stores two k-numbers, `lower` and `upper`. A value is *canonical* when it is

- the **empty set**: `lower` $= +\infty$ and `upper` $= -\infty$ (for two limbs,
  $(+\infty, 0)$ and $(-\infty, 0)$); or
- a **nonempty interval** $[\ell, h]$: neither bound is a NaN, $\ell \le h$, $\ell < +\infty$,
  $h > -\infty$, and each bound is a number of the format or an infinity (for two limbs: a
  finite normalized pair, or $(\pm\infty, 0)$).

It is *bounded* when both bounds are finite. The members of an interval are real numbers:
$[1, +\infty]$ does not contain $+\infty$. There is no NaN interval, and a bound is never a NaN.
The empty set is stored as $(+\infty, -\infty)$ because the hull of two intervals is then the
smaller lower bound and the larger upper bound, with no test, and the intersection likewise.

**Constructor.** Bounds that the program supplies are guarded, as for a `Ball`.

```
interval_make_1(lo, hi) -> (zl, zu)
  gl = guard(lo)
  gu = guard(hi)
  ok = le(gl, gu)                false with a NaN
  nl = lt(gl, const inf)
  mi = neg(const inf)
  nu = lt(mi, gu)
  va = and(ok, nl)
  v  = and(va, nu)               the pair describes an interval
  rv = lt(gu, gl)                reversed bounds; false with a NaN
  el = select(rv, const inf, mi)     what is returned for a pair that describes none:
  eu = select(rv, mi, const inf)     the empty set for reversed bounds, the whole line otherwise
  zl = select(v, gl, el)
  zu = select(v, gu, eu)
```

*Statement (`makes_interval`), in the IEEE model, for any two values of `T`:* the result is
canonical, and it is

- $[lo, hi]$ when $lo \le hi$, $lo < +\infty$ and $hi > -\infty$;
- **the whole line when a bound is a NaN**, whatever the other bound is, **and when both
  bounds are the same infinity**, $[+\infty, +\infty]$ or $[-\infty, -\infty]$;
- the empty set otherwise, that is when the bounds are reversed, $lo > hi$ (which includes
  $[+\infty, -\infty]$, and $lo = +\infty$ with a finite $hi$).

The first and the third are `numsToInterval` of IEEE 1788. The second is not: for a NaN the
standard's call fails and returns the empty set, and for the same infinity twice it returns
the empty set as well ([IEEE 1788](#ieee-1788)); Kairn has no exception by which to say that a
call failed. The owner decided both on 2026-11-20: the NaN first
([question 1](#open-questions)), the infinities when the public constructor showed what they
did ([deviation 23](phase0/decisions.md#deviations-from-the-brief-flagged)). A NaN among the
bounds means that a computation upstream failed, and says nothing about where the values are;
the empty set says that there are none, and a search that discards empty boxes would discard a
solution with it. The whole line is the answer that is always true. Milestone 1 made the same
choice for a `Ball` whose center is a NaN or infinite. An infinity given as a point, which is
what `Interval(a)` does with its one argument, is the same case: it is what an overflow
upstream leaves, and as the empty set it would be discarded. Reversed bounds are different:
$lo > hi$ describes no value at all, and stays the empty set. The second decision made the
listing shorter: a pair that describes no interval is the empty set exactly when it is
reversed, which one comparison tells, and that comparison is false with a NaN.

`interval_make_2` takes two canonical 2-limb values (objects, so no guard) and is the same
listing on the comparisons of two limbs: `le_2_2` and `lt_2_2` (the leading limbs alone would
not tell reversed bounds: $(1, 2^{-4})$ and $(1, 0)$ are reversed and have equal leading
limbs), and the leading limbs for the tests against infinity.
An infinite bound is returned as it is given, $(\pm\infty, \pm 0)$: the second limb is a zero of either sign.

*Checked:* `interval_1.py`, every pair of values of five formats, NaN and infinities included:
in the smallest, of 484 pairs, 229 give their interval, the 43 with a NaN and the 2 of the same
infinity twice the whole line, and 210 the empty set. *Risk: low.*

### What is stated of an interval kernel

For canonical operands $X$ and $Y$ and the result $Z$ of an operation $\circ$:

- **I1.** $Z$ is canonical.
- **I2.** $Z$ is empty exactly when an operand is.
- **I3. Containment.** For all real $x \in X$ and $y \in Y$: $x \circ y \in Z$. Unbounded
  operands are included.
- **I4. Tightness.** For nonempty operands, how far each bound of $Z$ is from the corresponding
  bound of the exact range $\{x \circ y\}$. Infinite bounds of the exact range are returned as
  such.
- **I5. Bounded when.** A condition on bounded operands under which $Z$ is bounded.

I1 to I3 are what a program relies on. I4 and I5 say that the kernel does not satisfy them by
returning the whole line.

*As built (2026-11-21):* these are the claim `encloses_interval`. The product of two limbs has one
clause more, **I6**: for nonempty operands, when one is $[0, 0]$ the result is $[0, 0]$, the
other unbounded included (the field `zero_factor`). The negation, the hull and the intersection
are exact: their bounds are those of the exact range.

### One limb

For one limb the bounds are computed by the directed primitives, so a sum or a difference is the
tightest interval of `T` that contains the exact range, always. A product is too, outside the
underflow range of [the directed product](#rounding-a-product-down-and-up).

```
interval_neg_1(xl, xu) -> (zl, zu)       interval_add_1(xl, xu, yl, yu) -> (zl, zu)
  zl = neg(xu)                             l  = add_down_1(xl, yl)
  zu = neg(xl)                             h  = add_up_1(xu, yu)
                                           nx = lt(xl, const inf)       X is not empty
interval_sub_1: the same as the sum,       ny = lt(yl, const inf)
  with l = sub_down_1(xl, yu)              ne = and(nx, ny)
  and  h = sub_up_1(xu, yl)                mi = neg(const inf)
                                           zl = select(ne, l, const inf)
                                           zu = select(ne, h, mi)
```

The product has no branch: the four products of bounds, each rounded down and up, then the least
of the four lower values and the greatest of the four upper ones. Scalar and packed code are the
same listing.

```
mul_dir_1(a, b) -> (d, v)                      interval_mul_1(xl, xu, yl, yu) -> (zl, zu)
  the lines of mul_down_1 and of mul_up_1        (d1, v1) = mul_dir_1(xl, yl)
  on one two_prod, down to                       (d2, v2) = mul_dir_1(xl, yu)
  dz = select(sd, pp, p)                         (d3, v3) = mul_dir_1(xu, yl)
  vz = select(su, sp, p)                         (d4, v4) = mul_dir_1(xu, yu)
  zz = or(za, zb)                                ma = lt(d2, d1);  da = select(ma, d2, d1)
  d  = select(zz, 0, dz)                         mb = lt(d4, d3);  db = select(mb, d4, d3)
  v  = select(zz, 0, vz)                         mc = lt(db, da);  l  = select(mc, db, da)
                                                 na = lt(v1, v2);  va = select(na, v2, v1)
                                                 nb = lt(v3, v4);  vb = select(nb, v4, v3)
                                                 nc = lt(va, vb);  h  = select(nc, vb, va)
                                                 the last five lines of interval_add_1
```

`mul_dir_1` differs from the public pair in one line: a zero factor gives the literal zero, not
the rounded product, so that $0 \cdot \infty = 0$. That is the rule of interval arithmetic for
the product of bounds: $[0, 0] \cdot X = [0, 0]$ for every nonempty $X$, and a bound $0$ of
$[0, +\infty]$ times a bound $+\infty$ contributes $0$, not a NaN
([Operations](phase0/operations.md#interval)). Two lines of a listing are written on one line
here to save space; each is still one operation.

**Statement, in the IEEE model, for canonical operands.**

- I1, I2, I3 as above, for the four kernels.
- **I4.** `interval_neg_1` is exact. For the sum and the difference, with $[lo, hi]$ the exact
  range: $z_\ell = \mathrm{RD}(lo)$ and $z_u = \mathrm{RU}(hi)$. For the product: the same when
  each of the four products of bounds is zero, infinite, or at least $P$ in magnitude; otherwise
  $z_\ell$ is $\mathrm{RD}(lo)$ or the number before it, and $z_u$ is $\mathrm{RU}(hi)$ or the
  number after it.
- **I5.** For bounded operands, $Z$ is bounded *exactly* when the exact range lies in
  $[-\Omega, \Omega]$.

*Checked:* `interval_1.py`: all 52 900 and 104 976 pairs of canonical intervals of two formats
of two bits, and samples of 61 000 to 146 000 pairs in three formats of three and four bits,
for the three operations; the exact range of a product is computed there without the rule
$0 \cdot \infty = 0$, by replacing an infinite bound with a number beyond every product of
interest.

*Proof.* I3 for the sum: $x \ge x_\ell$ and $y \ge y_\ell$ give
$x + y \ge x_\ell + y_\ell \ge z_\ell$ by the statement of `add_down_1`; a lower bound $-\infty$
gives $-\infty$. I3 for the product: for real $x \in [x_\ell, x_u]$ and $y \in [y_\ell, y_u]$,
$xy$ is between the least and the greatest of the four products of bounds, taken as extended
real numbers with $0 \cdot \infty = 0$. This is one lemma, proved twice over a linear function:
$xy \ge \min(x y_\ell, x y_u)$ because $t \mapsto xt$ is monotone, with the convention
covering $x = 0$, and each of those is at least the least of two products of bounds for the same
reason. Then the minimum of four lower bounds is a lower bound of the minimum: `lt` and `select`
compute a minimum of values that are not NaN, and none is, since no bound is a NaN and a zero
factor never meets an infinity. I4 is the statement of the primitives and the monotonicity of
$\mathrm{RD}$ and of a step. I5: a directed sum or product is infinite exactly when the exact
value is beyond $\Omega$ on its side; below $P$ a step never leaves the finite range.
I2 and the canonical form are the last selects. New lemmas: the extended product on a
rectangle; the IEEE-model statement of `mul_dir_1`. The rest is `IeeeExt.v`'s way with selects
and comparisons.

*Smallest precision:* 2. *Risk:* low for the sum, the difference and the negation; **medium**
for the product, for the number of cases of its IEEE-model proof (four candidates, each finite,
zero, or infinite). *As built (2026-11-21):* the four are proved in the IEEE model
(`IeeeInterval1.v`), the sum and the difference from precision 2, the negation and the product
from precision 1 (the descriptions' `min_precision`).

*Cost.* After inlining (`rules_report.py`): a sum is 6 rounded operations, 2 steps and 20
comparisons, selects and sign operations; a product is 8 rounded operations, 8 steps and 78 of
the others. A step is about ten integer operations in packed code
([Milestone 1](milestone1.md#the-radius-second-design)), so the product is dominated by its
steps; choosing the least pair $(p, e)$ before stepping would need one step per bound and is
[question 15](#open-questions).

*Not claimed:* the tightest interval for a product whose bounds have products below $P$; the
sign of a zero bound (IEEE 1788 asks for $-0$ as a lower bound and $+0$ as an upper one).

### Bounds of two limbs

The bounds of an `Interval<T, 2>` are 2-limb numbers, and no rounding mode and no error-free
transformation gives "the largest 2-limb number below the exact sum". What is computed instead
is a 2-limb number that is certainly below the exact result and close to it: the result of the
round-to-nearest kernel, moved outward by a bound of that kernel's own error.

First, the kernel with its error bound. It is the Milestone 1 ball with radii zero:

```
add_ball_2_2(x, y) -> (z, d)                   mul_ball_2_2(x, y) -> (z, d)
  (z0, z1) = add_2_2(x0, x1, y0, y1)             (z0, z1) = mul_2_2(x0, x1, y0, y1)
  az       = abs(z0)                             az       = abs(z0)
  t        = prod(az, const E)                   t        = prod(az, const E)
  d        = fma(t, const G, const H)            d        = fma(t, const G, const H)
```

$E$, $G$ and $H$ are the three constants of `ball_add_2`, and of `ball_mul_2` for the product
([the radius, second design](milestone1.md#the-radius-second-design)); no constant is new.

*Statement, real model:* $z$ is normalized, and $\lvert z - (x \circ y)\rvert \le d$. In the
claims: `normalized z`, the `error` entry of the center's kernel, and `encloses z d x+y` with no
ball name, the operands being points. *Proof:* the model of `ball_add_2` with $r_x = r_y = 0$
*is* this listing: there $s = \mathrm{RN}(0 + 0) = 0$ and $t = \mathrm{RN}(a_z E + 0)$, which is
the definition of `prod`. For the product, $p$, $q$ and $w$ are roundings of zero. So the
statement is `ball_add_2_correct` and `ball_mul_2_correct` (`Ball2.v`) after two rewritings.
*Checked:* `directed_2.py` compares the three outputs with those of the ball kernels, bit for
bit, on every case it runs. *Smallest precision:* 3 and 4. *Risk: low.*

Then the bound itself:

```
add_down_2_2(x, y) -> l                        add_up_2_2(x, y) -> h
  (z0, z1, d) = add_ball_2_2(x0, x1, y0, y1)     (z0, z1, d) = add_ball_2_2(x0, x1, y0, y1)
  zd          = eq(z0, 0)                        zd          = eq(z0, 0)
  dd          = select(zd, 0, d)                 dd          = select(zd, 0, d)
  nz          = neg(z1)                          w           = add_up_1(z1, dd)
  t           = add_up_1(dd, nz)                 (h0, h1)    = two_sum_ord(z0, w)
  w           = neg(t)          -RU(dd - z1) = RD(z1 - dd)
  (l0, l1)    = two_sum_ord(z0, w)

mul_dir_2_2(x, y) -> (l, h)                    sub_down_2_2(x, y), sub_up_2_2(x, y):
  (z0, z1, d) = mul_ball_2_2(x0, x1, y0, y1)     neg_2(y), then the sum
  nz          = neg(z1)
  t           = add_up_1(d, nz)
  wl          = neg(t)          -RU(d - z1) = RD(z1 - d)
  wu          = add_up_1(z1, d)
  (l0, l1)    = two_sum_ord(z0, wl)
  (h0, h1)    = two_sum_ord(z0, wu)
```

*As built (2026-11-20).* The first version of these listings computed the lower bound's second
limb as `w = sub_down_1(z1, dd)` and `wl = sub_down_1(z1, d)`. The bound $d$ is a fused result,
and the difference negates it inside `sub_down_1`, which the generator refuses
([Notation](#notation-and-vocabulary)); the listings compute minus the rounding up of $d - z_1$,
which is the same value, rounding being symmetric. Everything below speaks of
$w = \mathrm{RD}(z_1 - b)$, which is what they compute.

**A sum that is zero.** The two lines `zd` and `dd` of the sums replace the bound by zero when
the computed sum is zero. Without them a sum that is exactly zero would get the bounds $-H$ and
$H$, since $d$ is never below $H$, and $[0, 0] + [0, 0]$ would not be $[0, 0]$; this was
[question 2](#open-questions), settled on 2026-11-20. It is sound for the sum and only for the
sum, for the reason given in the proof: the bound of `add_2_2` is purely relative. The product
has no such lines: a product of two numbers that are not zero can be computed as zero, and the
bound must then stay.

**Statement, in the real model**, for normalized $x$ and $y$, with $v$ the exact $x + y$ or
$xy$; from $p = 3$ for the sums and $p = 4$ for the product.

- $l$ and $h$ are normalized.
- $l \le v \le h$.
- For the sums and the differences: the computed $z$ is zero exactly when $v = 0$, and then
  $l = h = 0$.
- Tightness, in the values of the kernel:
  $v - l \le 2b + \max\bigl(\eta,\ 2u\,(u\lvert z_0\rvert + b)\bigr)$, and the same for $h - v$,
  where $b$ is the bound that the listing subtracts: $d$ in the product, $dd$ in the sums (which
  is $d$ unless the sum is zero, and then both sides are zero).
- Tightness, in the exact value (the `outward` claim): $v - l \le A\lvert v\rvert + B$ and
  $h - v \le A\lvert v\rvert + B$, with

$$A = \frac{\bigl(2(1+u)^3\,G\,E + 2u^2\bigr)(1 + \mathrm{rel})}{1 - u}, \qquad
B = 2(1+u)^2\bigl(\tfrac12 G\eta + H\bigr) + \eta + \frac{2(1+u)^3\,G\,E + 2u^2}{1 - u}\,\mathrm{tiny},$$

  where $\mathrm{rel}$ and $\mathrm{tiny}$ are the two constants of the center kernel's bound
  ($\tfrac{3u^2}{1-4u}$ and $0$; $4u^2$ and $\tfrac32\eta$).

**The tightness constant.** With $c$ the constant of the center's kernel (3 and 4), $E$ is about
$c\,u^2$ and $G$ about 1, so $A$ is about $(2c + 2)u^2$: the bound is moved by $d$, which is
about $c\,u^2\lvert v\rvert$, from a result that is itself up to $d$ off, and the directed
rounding of the second limb adds at most its gap, $2u \cdot u\lvert v\rvert$. Computed exactly
(`constants.py`):

| | $A$, `double` | $B$, `double` | $A$, `float` | $B$, `float` |
|---|---|---|---|---|
| sum, difference | $8.000000000000009\,u^2$ | $2.000000000000002\,N \approx 2^{-1021}$ | $8.0000049\,u^2$ | $\approx 2^{-125}$ |
| product | $10.000000000000012\,u^2$ | $2.000000000000003\,N \approx 2^{-1021}$ | $10.0000068\,u^2$ | $\approx 2^{-125}$ |

So the width constant is $2c + 2$, below the $2c + 3$ that Phase 0 set as a target
([Operations](phase0/operations.md#interval)). The absolute term is twice the smallest normal
number: it is the $N$ that Milestone 1 put into $H$ so that a radius is never subnormal. In a
format of few bits the constants are far from these: $E$ and $G$ are expressions rounded up, and
at four bits $A$ is $16.8\,u^2$ for the sum. Measured away from the underflow range
(`directed_2.py`): the largest $(v - l)/(u^2\lvert v\rvert)$ was 8.54 at four bits and 6.81 at
five for the sum (where $A/u^2$ is 16.8 and 11.3), 9.78 and 8.38 for the product (19.7 and
14.1); over 2.0 million cases, no gap exceeded 0.65 of the bound in the kernel's values, nor
0.61 of the closed form.

*Proof.* Write $b$ for the bound that the listing subtracts: $d$ in the product, $dd$ in the
sums. Given $\lvert z - v\rvert \le b$, `sub_down_1` gives $w = \mathrm{RD}(z_1 - b)$, so
$z_0 + w \le z_0 + z_1 - b \le v$. `two_sum_ord` loses nothing: $l = z_0 + w$ exactly, and its
result is normalized. For the product, $\lvert z - v\rvert \le d$ is the statement of
`mul_ball_2_2`.

For the sums it has to be shown that $\lvert z - v\rvert \le dd$. When $z_0 \ne 0$, $dd = d$
and this is the statement of `add_ball_2_2`. When $z_0 = 0$, the pair $z$ is zero, because a
normalized pair whose leading limb is zero is zero (`normalized_2_zero`, `Normalized.v`). The
theorem of `add_2_2` (`add_2_2_correct`) says
$\lvert z - v\rvert \le \mathrm{rel}\,\lvert v\rvert$ with $\mathrm{rel} = \tfrac{3u^2}{1-4u}$,
which is below 1 from $p = 3$ (`rel_add_2_2`, `Ball2.v`). With $z = 0$ it reads
$\lvert v\rvert \le \mathrm{rel}\,\lvert v\rvert$, so $v = 0$: the error is zero, and zero is a
bound of it. Then $w = \mathrm{RD}(0 - 0) = 0$ and `two_sum_ord(0, 0)` is the zero pair.
Conversely, $v = 0$ gives $\lvert z\rvert \le 0$ by the same theorem.

Operands in the underflow range change nothing in this, and it is the point that makes the
rule sound. The theorem of `add_2_2` has no underflow term: it is proved in the model with
gradual underflow, for every normalized pair, limbs that are subnormal or zero included,
because a sum of two numbers of the format whose result is below the smallest normal number is
exact, and no operation of `add_2_2` is anything but a sum. So a computed zero cannot hide a
sum that underflow lost. In the IEEE model the same bound holds for finite operands whenever
$z_0$ is finite, whatever happened on the way (`add_2_2_ieee_correct`), and a $z_0$ that is
zero is finite. A $z_0$ that is an infinity or a NaN is not equal to zero and leaves $dd = d$;
with an infinite operand, as a bound of an unbounded interval is, `add_2_2` returns a NaN. For
the product the step fails: its bound is
$4u^2\lvert v\rvert + \tfrac32\eta$, and $z = 0$ only gives
$\lvert v\rvert \le \tfrac32\eta/(1 - 4u^2)$. `directed_2.py` checks on every sum it runs that
$z_0 = 0$ exactly when $v = 0$ and that both bounds are then zero: 24 155 of its 1.0 million
sums, at three to five bits, in formats whose operands go down to $\eta$. It also counts the
products that are computed as zero and are not zero: 6 285 of 1.0 million.

For the tightness,
$v - l = (v - z) + (z_1 - w)$; the first part is at most $b$, and
$z_1 - w = b + (z_1 - b - w)$, where the last term is less than the gap of the format at
$z_1 - b$, at most $\max(\eta, 2u\lvert z_1 - b\rvert)$, and $\lvert z_1\rvert \le u\lvert
z_0\rvert$ (`normalized_2_tail_rel`). The constants $A$ and $B$ of the closed form are those
of the listing without the two lines, and stay valid: $dd \le d$, so what held with $d$ holds
with $dd$; more simply, when $z_0 \ne 0$ the listing computes what it computed before, and
when $z_0 = 0$ both gaps are zero. The closed form bounds $d$ from above by the same two
facts that Milestone 1 used from below: a rounding to nearest is at most $(1 + u)$ times its
argument plus $\tfrac12\eta$, and $\lvert z_0\rvert \le \lvert z\rvert/(1 - u)$. The
$\tfrac12\eta$ is counted for the inner rounding only: the outer one, of $tG + H$, is of a
number that is at least $H \ge N$, in the normal range, where a rounding loses nothing absolute;
this is what the displayed $B$ assumes. All of it is real arithmetic over lemmas that exist;
none of it depends on the format's constants being close to their expressions. *Risk: low* for
containment and normalization, **medium** for the closed form, which is the first *upper* bound
of a radius that Kairn proves.

### The renormalization, and why it is not Fast2Sum

The decision taken before this page was to end the listing with `Fast2Sum(z0, w)`. Its
requirement is $\lvert z_0\rvert \ge \lvert w\rvert$, and that fails when the leading limb is
small: then $z_1 = 0$ and $w = -d$, where $d \ge H > N$, so the requirement fails for every
$\lvert z_0\rvert$ up to about the smallest normal number. Zero is among them in the product;
in the sums it no longer is, since the rule of the zero sum gives $w = 0$ there. The requirement
failed in 1 720 of the 14 161 cases of the complete enumeration at three bits, and in
thousands of cases of every other run (`directed_2.py`).

Where it fails, `Fast2Sum` need not return the sum of its operands. At three bits of precision,
with $z_0 = -7\eta$, $z_1 = 0$ and $d = 8\eta$: $w = -8\eta$, and `Fast2Sum` computes
$s = \mathrm{RN}(-15\eta) = -16\eta$, then $\mathrm{RN}(s - z_0) = \mathrm{RN}(-9\eta) = -8\eta$,
then $e = w - (-8\eta) = 0$. The pair $(-16\eta, 0)$ is not $z_0 + w = -15\eta$: the bound is no
longer "the kernel's result moved by $d$", and the tightness statement is lost. 112 cases of
that enumeration are of this kind. In all of them the pair was on the safe side of $z_0 + w$,
so the bound was still a bound; nothing says that it must be. From four bits on no such case
was found, in 408 000 cases where the requirement fails; but the proved lemma does not apply to
them, and a proof for them would be a new theorem about `Fast2Sum` with a weaker hypothesis.

`two_sum_ord` costs two sign operations, a comparison and two selects more, has the proved
`Fast2Sum` inside with its requirement established by the selects, and keeps the property that
makes it preferable to `TwoSum` in the IEEE model: its error term is finite whenever its sum is.

### Two limbs

```
interval_add_2(xl, xu, yl, yu) -> (zl, zu)
  (l0, l1) = add_down_2_2(xl0, xl1, yl0, yl1)      the finite cores
  (h0, h1) = add_up_2_2(xu0, xu1, yu0, yu1)
  al  = abs(l0);  fl = lt(al, const inf)           the lower bound is finite
  ah  = abs(h0);  fh = lt(ah, const inf)
  mi  = neg(const inf)
  a0  = select(fl, l0, mi)                         otherwise -inf, which is always a bound
  a1  = select(fl, l1, 0)
  b0  = select(fh, h0, const inf)
  b1  = select(fh, h1, 0)
  nx  = lt(xl0, const inf);  ny = lt(yl0, const inf);  ne = and(nx, ny)
  zl0 = select(ne, a0, const inf)                  an empty operand gives the empty set
  zl1 = select(ne, a1, 0)
  zu0 = select(ne, b0, mi)
  zu1 = select(ne, b1, 0)
```

`interval_sub_2` is the same on `sub_down_2_2(xl, yu)` and `sub_up_2_2(xu, yl)`, and
`interval_neg_2` is `neg_2` of each bound, exchanged. A bound that the finite core does not
return as a finite number becomes the infinity on its side. That covers two situations with one
rule: an operand that is unbounded on that side, where the infinite bound is the exact one, and
an overflow inside the core on bounded operands, where it is a valid bound and no more.

The product needs more, because an infinite bound times a finite one is an infinity of a
definite sign, which the finite core does not compute, and because of $0 \cdot \infty$:

```
mul_ext_2_2(x, y) -> (l, h)          x, y canonical, not NaN
  (c0, c1, e0, e1) = mul_dir_2_2(x0, x1, y0, y1)
  t   = prod(x0, y0)                 the infinite product, with its sign, when an operand is infinite
  ax  = abs(x0);  fx = lt(ax, const inf)
  ay  = abs(y0);  fy = lt(ay, const inf);  fo = and(fx, fy)        both operands are finite
  zx  = eq(x0, 0);  zy = eq(y0, 0);  zz = or(zx, zy);  nz = not(zz)
  ac  = abs(c0);  fc = lt(ac, const inf)
  ae  = abs(e0);  fe = lt(ae, const inf)
  mi  = neg(const inf)
  p0  = select(fc, c0, mi);         p1 = select(fc, c1, 0)         finite operands
  q0  = select(fe, e0, const inf);  q1 = select(fe, e1, 0)
  r0  = select(fo, p0, t);          r1 = select(fo, p1, 0)         an infinite operand
  s0  = select(fo, q0, t);          s1 = select(fo, q1, 0)
  l0  = select(nz, r0, 0);          l1 = select(nz, r1, 0)         a zero operand
  h0  = select(nz, s0, 0);          h1 = select(nz, s1, 0)

interval_mul_2: four calls of mul_ext_2_2 on the pairs of bounds, as interval_mul_1; the least of
  the four lower values and the greatest of the four upper ones by lt_2_2 and two selects each;
  then the empty set as in interval_add_2
```

*Statement of `mul_ext_2_2`, IEEE model, for canonical $x$, $y$ that are not NaN:* $l$ and $h$
are canonical and not NaN, and $l \le x \cdot y \le h$ as extended real numbers with
$0 \cdot \infty = 0$. A zero operand gives $l = h = 0$; otherwise an infinite operand gives
$l = h$, the infinity of the product's sign; otherwise the statement of `mul_dir_2_2` when its
results are finite. *As built (2026-11-20):* this is claimed as `normalized` and `outward` of each
output read in extended real numbers, with `zero_factor`, rather than as a `bound`
([decisions log](phase0/decisions.md#decisions-log)); the content is the one above.

**Statement of the interval kernels of two limbs, IEEE model, canonical operands.**

- I1, I2, I3.
- **I4.** For bounded operands and a bounded result, with $[lo, hi]$ the exact range:
  $lo - z_\ell \le A\lvert lo\rvert + B$ and $z_u - hi \le A\lvert hi\rvert + B$, with the $A$
  and $B$ of the operation. For the product this uses that $v \mapsto v - A\lvert v\rvert - B$
  does not decrease, since $A < 1$: the least of four values each close to its product is close
  to the least product. An infinite bound of the exact range is returned as that infinity.
- **I5.** For bounded operands, $Z$ is bounded when no member of the exact range exceeds
  $2^{e_{\max}-2}$ in magnitude, a quarter of the overflow threshold. (*As built:* claimed so.
  The milestone also proved that `add_2_2` itself does not overflow while both leading limbs are
  at most $\Omega/2$, half the range, `IeeeAdd22Top.v`; the midpoint of two limbs uses it. The
  outward move and the renormalization are not covered by that proof, and I5 keeps the quarter.)
- **Zero, for the sum and the difference.** A bound of the exact range that is zero is returned
  as zero. So $[0, 0] + [0, 0]$ is $[0, 0]$, and $X - X$ is $[0, 0]$ when $X$ is one point. This
  is the third item of the statement of the directed sums; a sum of bounds that is zero is far
  from the overflow threshold, so its core is finite. The product has the rule of the zero
  operand instead: $[0, 0] \cdot X$ is $[0, 0]$ for every nonempty $X$.

*Checked:* `interval_2.py`, 12 000 to 39 000 pairs of nonempty intervals per operation and
format at three, four and five bits, a third of them with an unbounded operand; in the sums,
810 to 2 849 bounds of the exact range were zero, and each was returned as zero. Measured
there, not claimed: the first unbounded result of bounded operands appeared at 0.62, 0.58 and
0.97 of the threshold for the sum (the 0.55 to 0.62 that
[Milestone 1](milestone1.md#what-is-proved-about-an-arithmetic-kernel) measured for `add_2_2`),
and at 0.92 and 0.98 for the product.

*Proof.* If a bound of the result is finite, the leading limb returned by its core is finite;
every value of the core reaches that limb through additions, products and fused operations,
except inside `sub_down_1` and `two_sum_ord`, whose IEEE-model statements say that a finite
result has finite operands here ($d$ is nonnegative or $+\infty$, and $z_1 - \infty$ is not
finite). So $z_0$ and $d$ are finite, the bridge of `add_2_2` or `mul_2_2` applies, and the
real-model statement of the core holds: this is the argument of
[B3](milestone1.md#ball-kernels) for a ball. The select of the sums fits in it: it replaces $d$
by zero only when $z_0$ is zero, which is a finite $z_0$, and then $d = H$ was finite as well.
A bound that is not finite is replaced by the
infinity on its side. I5 is statement 3 of the center's kernel and a bound on the outward move,
as in [B4](milestone1.md#when-the-result-is-a-finite-ball). I3 for the product is the lemma of
one limb.

*Smallest precision:* 3 for the sum and the difference, 4 for the product. *Risk:* medium for
the sum, **high** for the product: it is the largest listing of the milestone (96 rounded
operations, 8 steps and 262 comparisons, selects and sign operations after inlining, by
`rules_report.py` on the listing as built; the first version of this page counted 258), and its
IEEE-model proof multiplies the cases of `mul_ext_2_2` by four. *As built (2026-11-21):* both are
proved, in the IEEE model (`IeeeIntervalMul2.v`); `interval_mul_2` is an ordinary inline function and
not forced inline ([Inlining and compile time](#inlining-and-compile-time)).

*Not claimed.*

- That an exact result gives a degenerate interval. The outward move does not know that the
  center's kernel made no error: $[1, 1] + [1, 1]$ is not $[2, 2]$ but an interval of width
  $2d$ around 2. Zero is the one exception, stated above: a sum or a difference that is exactly
  zero is returned as zero, and so is a product with the interval $[0, 0]$. As first decided the
  sum had no such rule, and $[0, 0] + [0, 0]$ was $[-H, H]$ with $H = N + 2\eta$
  ([question 2](#open-questions)). The rule is for an exact zero only: a sum that is tiny and
  not zero still gets a bound about $H$ away, on each side.
- That a product whose exact range has a bound at zero keeps it. $[0, a] \cdot [b, c]$ with
  positive bounds has the lower bound 0 from the two corners with a zero factor, but the corner
  $a \cdot b$ contributes its own lower bound, which is negative when $ab$ is below about $H$.
- A finite bound at an overflow. With bounded operands whose sum or product overflows, the
  result is the whole line, where `Interval<T, 1>` returns $[\Omega, +\infty]$. Keeping the sign
  there needs a constant of the top of the range in the IR ([question 3](#open-questions)).
- That the cost is acceptable for anything but a comparison with `Ball`: a sum is 56 rounded
  operations where `ball_add_2` is 23. `Ball` is the cheap enclosure from two limbs on, as
  Phase 0 said.

## One enclosure interface

`Interval<T, k>` and `Ball<T, k>` answer the same questions, so that an algorithm can be written
once and run on either. Every answer is safe: a bound is on the right side, a set returned
contains what it should, and a predicate that says yes is right. For an `Interval`, and for a
`Ball` of one limb short of an overflow, the predicates are also exact; for a `Ball` of two
limbs they are safe and
can decline to answer very close to the boundary, because an exact answer would need the sum of
five limbs.

Kernels of this section are compositions of comparisons, selects and the kernels above. Their
names are `interval_NAME_k` and `ball_NAME_k`; the listings of the short ones are in the table.

| Function | `Interval<T, 1>` | `Interval<T, 2>` | `Ball<T, 1>` | `Ball<T, 2>` |
|---|---|---|---|---|
| `lower()`, `upper()`, k-numbers | the stored bounds | the stored bounds | the bounds of `ball_to_interval_1`: $\mathrm{RD}(c - r)$, $\mathrm{RU}(c + r)$ | the bounds of `ball_to_interval_2`: within $A\lvert v\rvert + B$ of $c \mp r$, and zero when $c \mp r$ is zero |
| `lower_as<T>()`, `upper_as<T>()` | the stored bounds | `to_down_2`, `to_up_2`: the exact roundings | as `lower`, `upper` | `sub_down_1(to_down_2(c), r)`, `add_up_1(to_up_2(c), r)`: a bound, less than one gap of `T` at $c$ plus one at the result from $c \mp r$. **Claimed less** (2026-11-21): a bound on its side within $5u(\lvert c\rvert + r) + 3\eta$ of $c \mp r$ (`ball_lower_as_2`, `ball_upper_as_2`) |
| `midpoint()` | `interval_mid_rad_1` | `interval_mid_rad_2` | the center | the center |
| `radius()`, a `T` | `interval_mid_rad_1`: the smallest radius of `T` for that midpoint | `interval_mid_rad_2`: a radius for that midpoint | the radius | the radius |
| `contains(t)`, $t$ a `T` or a k-number | `le(xl, t)`, `le(t, xu)`, $t$ finite: exact | the same with `le_2_1`, `le_1_2`, `le_2_2`: exact | $\lvert t - c\rvert \le r$ by exact pairs: exact | certain |
| `contains(Y)`, $Y \subseteq X$ | `le(xl, yl)` and `le(yu, xu)`: exact | the same: exact | $\lvert c_y - c_x\rvert \le r_x - r_y$ by exact pairs: exact | certain |
| `certainly_positive()`, `certainly_negative()` | $0 < x_\ell < +\infty$; $-\infty < x_u < 0$ | the same on the leading limbs | `lt(r, c)`; `lt(c, neg(r))`: exact | `lt_1_2(r, c)`; `lt_2_1(c, neg(r))`: exact |
| `certainly_zero()` | $x_\ell = x_u = 0$ | the same | $c = 0$ and $r = 0$ | the same |
| `hull(Y)` | the smaller lower bound, the larger upper bound: exact | the same with `lt_2_2`: exact | `ball_hull_1`: contains both | `ball_hull_2` |
| `intersection(Y)` | the larger lower bound, the smaller upper bound, empty if they cross: exact | the same: exact | `ball_intersection_1`: contains $X \cap Y$ | `ball_intersection_2` |
| `split()` | $[x_\ell, m]$, $[m, x_u]$, $m$ the midpoint: their union is $X$ | the same | `ball_split_1`: two balls that cover $X$ | `ball_split_2` |
| `is_empty()`, `is_whole()` (first written `is_entire()`) | $x_\ell = +\infty$; $x_\ell = -\infty$ and $x_u = +\infty$ | the same on the leading limbs | $r$ is a NaN; $r = +\infty$ | the same |
| to the other type | `interval_to_ball_1` | `interval_to_ball_2` | `ball_to_interval_1` | `ball_to_interval_2` |

The expressions in the two `Ball` columns are for finite balls. A kernel of a `Ball` first
selects the two special states, by the tests of `is_empty` and `is_entire`, to the values of
[the table below](#the-empty-set-and-the-whole-line): on its own `sub_down_1(c, r)` is a NaN
for the empty ball, and $r_x - r_y$ is a NaN for two whole lines. For an `Interval` the
comparisons of the stored bounds already give those values for `contains`, the hull and the
intersection, the empty set included; the signs and the three-valued comparisons add the test
of emptiness that their conditions show; `midpoint`, `radius` and `split` select the special
values, as the listing of `interval_mid_rad_1` does.

**As built (2026-11-21).** Every cell of the table has its kernel, generated and proved in the
IEEE model, of one limb and of two: `interval_NAME_k` for the predicates (`interval_empty_k`,
`interval_entire_k`, `interval_contains_k`, `interval_subset_k`, `interval_positive_k`,
`interval_negative_k`, `interval_zero_k`), the comparisons and the relations of IEEE 1788;
`ball_NAME_k` for those of a ball; and the bounds of a ball as numbers of `T` are
`ball_lower_as_k` and `ball_upper_as_k`. Two cells claim less than the table says, each marked:
the split of an interval (below) and `lower_as` of a `Ball<T, 2>` (in the table). The hull and
the intersection of balls return an operand as it is in a conditional form, the first form being
false ([Hull, intersection and split of balls](#hull-intersection-and-split-of-balls)). The predicate of the whole
line is `is_whole()` on both types (the ruling of 2026-11-21); its kernels keep the name
`interval_entire_k`. On this tree (the state before the public interface was completed, later on
2026-11-21: see the note below) the public headers have the part of the interface that
`Interval` and `Ball` had headers for when they were written: for `Interval`, the bounds,
`lower_as` and `upper_as`, the hull and the intersection, and for one limb the midpoint, the
radius, the split and the conversions; for `Ball`, `lower_as`, `upper_as`, the midpoint, the
signs, the state tests, the conversions of one limb, the ball of two limbs from two `T`
(`ball_from_interval_2`) and the narrowing of a ball of two limbs (`ball_narrow_2_1`). The
signs of a `Ball` are written in the header with the comparisons that `ball_positive_k`,
`ball_negative_k` and `ball_zero_k` make. The predicates, the comparisons, the
relations, `contains`, and for two limbs the midpoint, the radius, the split and the conversions
have their proved kernels and no public function yet.

*As built (2026-11-21, the public interface).* Every cell of the table is a public function now,
and none of the 53 kernels of this section is without one. The types the two classes share are
in `kairn/enclosure.hpp` (`Trit`, `certainly`, `possibly`, `Split`, `MidRad`), which
`interval.hpp` and `ball.hpp` include. Beyond the table:

- `mid_rad()` returns the midpoint and the radius from one call of the kernel; `midpoint()` and
  `radius()` each run it whole.
- `member(t, X)` is the three-valued form of `contains(t)`: for a `Ball<T, 2>` it is the only
  way to ask whether a point is certainly not a member.
- `contains(Y)` is a template on the number of limbs of `Y`, so that a point never converts to
  a set: `contains(+inf)` would otherwise have become the question about the interval of an
  infinite point, another kernel with another answer.
- `lower()` and `upper()` of a `Ball<T, 2>` each compute both bounds (`ball_to_interval_2`), and
  `Ball<T, 1>::from_interval` is `ball_from_interval_1`.
- The signs of a `Ball` call `ball_positive_k`, `ball_negative_k` and `ball_zero_k`, which make
  the comparisons the header made by hand: no result changed.
- The hull and the intersection of balls return an operand "as it is", the sign of a zero
  included, which no ball built by a public constructor can show (the guard of the constructor
  turns $-0$ into $+0$): the test of the public functions builds its operands from the results
  of kernels.
- A bisection needs its own test of progress, since a split is not claimed at the midpoint. For
  intervals "a part smaller than its parent" serves. For balls it does not: near the limit of
  the precision the parts of a split are barely smaller, both are kept, and the work doubles at
  each step. The documentation gives "the radius of each part at most 3/4 of the parent's".

**Claimed less than this page asks** (2026-11-21), *the split of an interval.* The table asks
the two halves at the midpoint. The claim (`splits`) is that both parts are canonical, empty
together exactly when $X$ is, and otherwise nonempty intervals $[x_\ell, p]$ and $[p, x_u]$ that
meet at a point $p$ of $X$; it does not say which point. The kernels split at the midpoint of
`interval_mid_rad_k`, which for two limbs is moved into $[x_\ell, x_u]$ first (a finite bound of
two limbs can lie beyond $\Omega$, and then the midpoint $\pm\Omega$ of the half-line is outside
it, and the point is the bound). The hand theorem `interval_split_1_correct`
(`IeeeIntervalConvert.v`) proves that the point is the midpoint for one limb, and
`interval_split_2_correct` (`IeeeIntervalConvert2.v`) that it is the midpoint moved into $X$ for
two.

**Exact pairs.** For a ball of one limb the bounds $c \pm r$ are not numbers of `T`, but the
difference of two numbers of `T` is an exact normalized pair, by `two_sum_ord`, and pairs are
compared exactly by the kernels of Milestone 1. So $\lvert t - c\rvert \le r$ is
`le_2_1(abs_2(two_sum_ord(t, neg(c))), r)` (with $t$ guarded first, as a value from the
program: rule R3), and $Y \subseteq X$ is
`le_2_2(abs_2(two_sum_ord(cy, neg(cx))), two_sum_ord(rx, neg(ry)))`. A difference that
overflows gives a false answer, which is then the right one: a distance beyond $\Omega$ exceeds
every radius. *Checked:* `enclosure_1.py`, every ball and every point of four formats, and
36 000 to 48 000 pairs of balls per format.

**Certain.** For a ball of two limbs, with $(z, e)$ = `add_ball_2_2(t, neg_2(c))`, so that
$\lvert (t - c) - z\rvert \le e$:

```
ball_contains_point_2(c, r, t) -> (yes, no)
  (z0, z1, e) = add_ball_2_2(t0, t1, neg(c0), neg(c1))
  hi  = radd(abs_upper_2(z0, z1), e)                 >= |t - c|
  wd  = to_down_2(abs_2(z0, z1))
  lo  = neg(add_up_1(e, neg(wd)))                    -RU(e - wd) = RD(wd - e) <= |t - c|
  yes = le(hi, r)
  na  = lt(r, lo)
  ta  = abs(t0);  ft = lt(ta, const inf)             t is finite
  ne  = eq(r, r)                                     the ball is not empty
  ok  = and(ft, ne)
  no  = or(na, not(ok))
```

*As built (2026-11-20).* The first version wrote `lo = sub_down_1(to_down_2(abs_2(z0, z1)), e)`,
which negates $e$, a fused result: the listing computes the same value as minus the rounding up
of the opposite ([Notation](#notation-and-vocabulary)). And `no` is also true for the empty set
and for a $t$ that is not a finite number, of which no ball has a member; the first version
answered *unknown* there.

*Statement (`trit`):* `yes` implies $\lvert t - c\rvert \le r$, `no` implies
$\lvert t - c\rvert > r$, and they are never both true. `contains` returns `yes`. *Checked:*
`enclosure_2.py`: of 40 000 tests per format, 3 to 17% were undecided, in formats of three to
five bits where $e$ is large; with $e \approx 3u^2\lvert t - c\rvert + 2^{-1022}$ in `double`
the undecided band is that thin. *Not claimed:* an exact answer. It needs the sign of a sum of
five limbs, which is arithmetic of more than two limbs ([question 8](#open-questions)).

*As built (2026-11-21): the band is wider than this paragraph says.* `hi` and `lo` are numbers of
`T`, so besides $e$ each loses up to a gap of `T` at the radius or the distance, $G$, which is
about $2u$ times them. The answer is given unless
$\bigl\lvert\lvert t - c\rvert - r\bigr\rvert < 2e + 3G$, and for the comparisons of balls and
`contains(Y)` unless the margin is below $2e + 4G$: it is $G$, not $e$, that dominates unless the
radius is small against the distance. The band is not claimed; `predicates_2.py` asserts it on
20 000 cases at three, four and five bits, and the largest margin of an answer not given was
2.3 units of $2e + G$ ([Claims of the enclosure interface](../architecture.md#claims-of-the-enclosure-interface-predicates-and-comparisons)).

### Midpoint, radius and the conversions

```
interval_mid_rad_1(xl, xu) -> (m, r)
  om = pred(const inf);  mo = neg(om)                the largest finite number, and its opposite
  ml = lt(xl, mo);  l = select(ml, mo, xl)           the bounds, brought into [-Omega, Omega]
  mu = lt(om, xu);  h = select(mu, om, xu)
  hl = prod(l, const 1/2);  hu = prod(h, const 1/2)
  ma = add(hl, hu)
  ca = lt(ma, l);  mb = select(ca, l, ma)            moved into [l, h] if a halving underflowed
  cb = lt(h, mb);  mc = select(cb, h, mb)
  ra = sub_up_1(mc, l);  rb = sub_up_1(h, mc)
  rm = lt(ra, rb);  rc = select(rm, rb, ra)
  md = select(ml, mo, mc);  me = select(mu, om, md)  a half-line: the largest number of its sign
  bo = and(ml, mu);  mf = select(bo, 0, me)          the whole line: 0
  un = or(ml, mu);   rd = select(un, const inf, rc)
  ne = lt(xl, const inf)
  m  = select(ne, mf, const nan)
  r  = select(ne, rd, const nan)
```

*Statement, IEEE model, canonical $X$.* If $X = [\ell, h]$ is bounded: $\ell \le m \le h$;
$\lvert m - \tfrac{\ell + h}{2}\rvert \le u\,\lvert\tfrac{\ell + h}{2}\rvert + \eta$; and $r$ is
the smallest number of `T` with $[m - r, m + r] \supseteq X$. The whole line gives $(0, +\infty)$;
$[\ell, +\infty]$ gives $(\Omega, +\infty)$ and $[-\infty, h]$ gives $(-\Omega, +\infty)$; the
empty set gives two NaN. These are the values of `mid` and `rad` in IEEE 1788, as its public
test cases have them ([IEEE 1788](#ieee-1788)). The move into $[\ell, h]$ is not decoration:
for $[\eta, \eta]$ both halvings round to zero and the sum of the halves is $0$, outside the
interval. *Checked:* `enclosure_1.py`, every canonical interval of five formats. *Risk: low.*

For two limbs the same steps use kernels of two limbs: the halves by `mul_pow2_2`, their sum by
`add_2_2`, the moves into $[\ell, h]$ by `lt_2_2`, and each side of the radius by
`radd(to_up_2(z), e)` with $(z, e)$ = `add_ball_2_2` of the difference, which is nonnegative
because the bound of `add_2_2` is relative. *Statement:* $\ell \le m \le h$, $m$ normalized,
$\lvert m - \tfrac{\ell+h}{2}\rvert \le \tfrac{3u^2}{1-4u}\lvert\tfrac{\ell+h}{2}\rvert + 2\eta$,
and $[m - r, m + r] \supseteq X$; the smallest radius is not claimed. *Checked:*
`enclosure_2.py`. *Risk: medium* (a long listing; every step has its lemma).

*As built (2026-11-21).* `interval_mid_rad_2` is this listing, proved in the IEEE model
(`IeeeIntervalConvert2.v`), with the constants above. Two things are more precise than this
paragraph. The midpoint is a canonical number of two limbs for every canonical $X$ (two NaN for
the empty set, two zeros for the whole line, $(\pm\Omega, +0)$ for a half-line), and finite for
every bounded $X$: the sum of the two halves cannot overflow, because `add_2_2` is proved not to
overflow when both leading limbs are at most $\Omega/2$, half the range (`IeeeAdd22Top.v`; the
bound proved in Milestone 1, and the one the interval sums claim, is a quarter). The radius can
be $+\infty$ for a bounded interval near the top of the range: a side of it, `radd` of a rounding
up, can step past $\Omega$, and the listing makes such a side $+\infty$; it is finite when both
bounds are at most $2^{e_{\max}-2}$ in magnitude (the claim's `finite_when`). An infinite radius
still covers $X$, so the statement above holds as written.

**Interval to ball.** `interval_to_ball_k` is `interval_mid_rad_k` followed by two selects: an
unbounded interval becomes the whole line, whose center is 0 and not the $\pm\Omega$ of a
half-line; the empty set becomes the empty ball. *Statement:* the ball is canonical and contains
the interval; it is empty exactly when the interval is. *As built (2026-11-20):* one select, of
the center, where the radius is $+\infty$ (a select per limb of the center for two limbs): the
radius of an unbounded interval is already $+\infty$, and that of the empty set a NaN, with a NaN
midpoint, which is the empty ball. For two limbs the ball is finite when both bounds are at most
$2^{e_{\max}-2}$ in magnitude, and otherwise may be the whole line, as the radius above.

**Ball to interval.**

```
ball_to_interval_1(c, r) -> (zl, zu)             ball_to_interval_2(c, r) -> (zl, zu)
  l  = sub_down_1(c, r)                            nr       = neg(r)
  h  = add_up_1(c, r)                              (n0, n1) = make_2(nr)
  ne = eq(r, r)            not the empty ball      (p0, p1) = make_2(r)
  mi = neg(const inf)                              (l0, l1) = add_down_2_2(c0, c1, n0, n1)
  zl = select(ne, l, const inf)                    (h0, h1) = add_up_2_2(c0, c1, p0, p1)
  zu = select(ne, h, mi)                           then the selects of interval_add_2, with
                                                   ne = eq(r, r)
```

*As built (2026-11-20):* the first version passed $(-r, 0)$ and $(r, 0)$ to the directed sums;
the listing makes those pairs by `make_2`, whose guard leaves a radius as it is, so that no limb
is added to a literal zero, which the C++ printer would write as an addition of $+0$, the form of
a guard. The values are the same.

*Statement:* the interval is canonical and contains the ball; it is empty exactly when the ball
is; the whole line gives $[-\infty, +\infty]$ (by the same operations: $0 - \infty$ rounded down
is $-\infty$). For one limb it is the *smallest* interval of `T` that contains the ball. For two
limbs each bound is within $A\lvert v\rvert + B$ of $c \mp r$, the constants of the sum, and a
bound $c \mp r$ that is exactly zero is returned as zero, by the rule of the directed sums: the
ball of center $r$ and radius $r$ gives an interval whose lower bound is $0$, not $-H$. These
are the values of `lower()` and `upper()` of a `Ball<T, 2>`. *As built:* the claim
(`interval_of_ball`) adds that for a finite ball the interval is bounded when no member exceeds
$2^{e_{\max}-2}$ in magnitude; both kernels are proved in the IEEE model (`IeeeIntervalConvert.v`,
`IeeeBallConvert2.v`).
*Checked:* `enclosure_1.py`; `enclosure_2.py`, where 2 to 128 of the 80 000 bounds of each
format were exactly zero. *Risk: low.*

**A ball from an interval of two `T`.** A program that holds an interval of `double` can make a
ball of two limbs whose center is the exact midpoint: the sum of two numbers of `T` is an exact
pair.

```
ball_from_interval_2(lo, hi) -> (cw, rw)
  gl = guard(lo);  gu = guard(hi)                    values from the program (rule R3)
  hl = prod(gl, const 1/2);  hu = prod(gu, const 1/2)
  (c0, c1) = two_sum_ord(hl, hu)                     the exact sum of the halves
  gn = neg(gl);  hn = prod(gn, const 1/2)            minus the lower half, a product of its own
  d  = add_up_1(hu, hn)                              RU(hi/2 - lo/2)
  bl = prod(hl, const 2);  bu = prod(hu, const 2)    the halves doubled back, exactly
  xl = eq(bl, gl);   xu = eq(bu, gu);  xx = and(xl, xu)     both halvings were exact
  dn = succ(d)                                       the number after d: at least d + eta
  r  = select(xx, d, dn)
  ok = le(gl, gu);  nl = lt(gl, const inf);  mi = neg(const inf);  nu = lt(mi, gu)
  va = and(ok, nl);  v = and(va, nu)                 the pair describes an interval
  fl = lt(mi, gl);  fu = lt(gu, const inf);  f = and(fl, fu)     and a bounded one
  k0 = select(f, c0, 0);  k1 = select(f, c1, 0);  s = select(f, r, const inf)
  rv = lt(gu, gl)                                    reversed bounds; false with a NaN
  wc = select(rv, const nan, 0)                      for a pair that describes no interval: the
  wr = select(rv, const nan, const inf)              empty set for reversed bounds, the whole line otherwise
  cw0 = select(v, k0, wc);  cw1 = select(v, k1, wc);  rw = select(v, s, wr)
```

*Statement, IEEE model, any two values of `T`.* The result is a canonical ball.

- If $lo \le hi$ and both are finite: it contains $[lo, hi]$. When neither bound is an odd
  multiple of $\eta$ below $2N$ (so that halving is exact), the center is $\tfrac{lo + hi}{2}$
  exactly and the radius is $\mathrm{RU}\bigl(\tfrac{hi - lo}{2}\bigr)$, the smallest of `T` for
  that center. Otherwise the center is within $\eta$ of the midpoint and the radius is the
  number after $d$, with $d$ the difference of the two rounded halves, rounded up. That number
  is at least $d + \eta$, since no two numbers of the format are closer than $\eta$, and
  $d + \eta$ is enough: with the halves $h_u = \tfrac{hi}{2} + a$ and
  $h_\ell = \tfrac{lo}{2} + b$, where $\lvert a\rvert, \lvert b\rvert \le \tfrac12\eta$, the
  center is $\tfrac{lo + hi}{2} + a + b$, the radius needed is
  $\tfrac{hi - lo}{2} + \lvert a + b\rvert$, and $d \ge h_u - h_\ell = \tfrac{hi - lo}{2} + a - b$,
  so the radius needed is at most $d - a + b + \lvert a + b\rvert \le d + \eta$. Halving first
  is what keeps $[\Omega, \Omega]$ from overflowing; the price is at the other end of the range.
- If $lo \le hi$ and a bound is infinite ($[-\infty, hi]$, $[lo, +\infty]$, $[-\infty, +\infty]$):
  the whole line. A ball cannot be a half-line.
- **If a bound is a NaN, whatever the other bound, or both bounds are the same infinity: the
  whole line**, center $0$ and radius $+\infty$. These are the decisions of 2026-11-20 for
  `Interval(lo, hi)` ([values of an interval](#values-of-an-interval)), for the same reason,
  and it is also what a `Ball` already does with a center that is a NaN or infinite.
- Otherwise, that is $lo > hi$: the empty set.

In each case the ball is the one that `Interval(lo, hi)` followed by the conversion to a ball
has for its special states: the two routes agree on which pairs give the empty set and which
the whole line.

*Checked:* `enclosure_1.py`, every pair of values of five formats, NaN and infinities included:
containment in every case, the smallest radius when both halvings are exact, and the number
after $d$ otherwise.
*Proof:* `two_sum_ord`; `add_up_1` (the difference of the halves is computed as the sum of the
upper half and of the half of the negated lower bound, and the doubling as a product by 2: the
generator refuses the negation of a fused result and a value added to itself, because some
compilers fuse them); a halving is exact exactly when doubling it back gives the
operand, and is off by at most $\tfrac12\eta$ otherwise; the step, by the inequality above. The
first version of this listing computed $\mathrm{RN}(d + \eta)$ and then stepped; one step from
$d$ is never larger, and needs no subnormal constant
([Notation](#notation-and-vocabulary)). *Risk: low.* `Ball<T, 1>` from two `T`
is `interval_make_1` followed by `interval_to_ball_1`, so it has the same cases: a NaN bound, or
the same infinity twice, gives the whole line through the whole-line interval, and $lo > hi$
the empty ball through the empty interval.

*As built (2026-11-21).* `ball_from_interval_2` is the listing above, proved in the IEEE model
(`IeeeBallConvert.v`); its claim, `makes_ball` with `midpoint_when`, is the statement above, the
center the exact midpoint and the radius the smallest when $lo/2$ and $hi/2$ are numbers of the
format. **Claimed less than this page asks:** when a halving is not exact the claim says only
that the finite ball contains $[lo, hi]$; that the center is then within $\eta$ of the midpoint,
and the radius the number after $d$, is what the listing computes and `enclosure_1.py` checks,
not a claim. `Ball<T, 1>` from two `T` became a kernel of its own, `ball_from_interval_1`, which
computes the values of `interval_make_1` followed by `interval_to_ball_1` in another order:

```
ball_from_interval_1(lo, hi) -> (cw, rw)
  gl = guard(lo);  gu = guard(hi)
  ok = le(gl, gu);  nl = lt(gl, const inf);  mi = neg(const inf);  nu = lt(mi, gu)
  va = and(ok, nl);  v = and(va, nu)                 the pair describes an interval
  rv = lt(gu, gl)                                    reversed bounds
  tl = select(v, gl, 0);  tu = select(v, gu, 0)      [0, 0] where it describes none
  (c, r) = interval_to_ball_1(tl, tu)
  ec = select(rv, const nan, 0);  er = select(rv, const nan, const inf)
  cw = select(v, c, ec);  rw = select(v, r, er)
```

Selecting the whole line or the empty interval first, as `interval_make_1` does, made GCC 13 on
x86-64 duplicate the halving on the path of a constant bound, which the object-code check
refuses; and $[0, 0]$ in place of a pair that describes no interval keeps constant evaluation
away from a NaN and from $+\infty - \infty$, so that the ball of every pair is a constant
expression. Its claim is `makes_ball` with `rel` $u$, `abs` $\eta$ and `smallest_radius`: the
cases above, and for finite $lo \le hi$ a center within $u\lvert m\rvert + \eta$ of the midpoint
$m$, between the bounds, with the smallest radius for it. Proved (`IeeeBallSets.v`); from
precision 2. No public function calls it yet (the state before the public interface was
completed on 2026-11-21: `Ball<T, 1>::from_interval` calls it since, [One enclosure
interface](#one-enclosure-interface)).

**A ball of one limb from a ball of two.** `ball_narrow_2_1`, which the first version of this page
did not list, is the narrowing that `Ball<T, 1>(Ball<T, 2>)` makes:

```
ball_narrow_2_1(c, r) -> (cz, rz)
  a  = abs(c1)
  rz = radd(r, a)                    the radius widened by the second limb, rounded up
  wh = eq(rz, const inf)
  cz = select(wh, 0, c0)             the whole line when the radius overflows
```

*Statement* (`encloses`, B1 to B4 of [Milestone 1](milestone1.md#ball-kernels)): the result is
canonical, empty exactly when the operand is, contains it, and is a finite ball when
$\lvert c\rvert + r \le 2^{e_{\max}-2}$. Proved in the IEEE model (`IeeeBallConvert.v`); from
precision 2.

### Hull, intersection and split of balls

- `ball_hull_k(X, Y)`: both balls to intervals, the hull of the intervals, back to a ball. If $X$
  is empty, $Y$ is returned as it is; if $Y$ is empty and $X$ is not, $X$ (the first version:
  "if an operand is empty the other is returned as it is", below). *Statement:* the result is
  canonical and contains $X \cup Y$. Not claimed: the smallest such ball.
- `ball_intersection_k(X, Y)`: both to intervals, the intersection, back to a ball. If $X$ is the
  whole line, $Y$ is returned as it is; if $Y$ is and $X$ is not, $X$; if one is empty, the empty
  set.
  *Statement:* the result is canonical and contains $X \cap Y$; it is empty only if
  $X \cap Y$ is. Not claimed: that it is inside $X$ or $Y$ (the two outward conversions can
  make it stick out by a rounding), nor that it is empty whenever the balls are disjoint.
- `ball_split_k(X)`: two balls, the first containing $[c - r, c]$ and the second $[c, c + r]$.

*As built (2026-11-21).* The hull and the intersection are proved in the IEEE model
(`IeeeBallHull.v`), for one limb and for two, and claim (`ball_set`) containment and an operand
returned as it is, the limbs themselves, in a conditional form: for the hull, the result is empty
exactly when both operands are, it is $Y$ when $X$ is empty, and $X$ when $Y$ is empty and $X$ is
not; for the intersection, it is empty when an operand is, $Y$ when $X$ is the whole line, and
$X$ when $Y$ is the whole line and $X$ is not. The first form, "the other is returned as it is"
for either operand, was refuted: when both are special the result is one of them, and two empty
balls can differ in their NaNs and two whole lines in the sign of the zero of their centers, so
no result is both. `ball_hull_1` is the composition the first item says, with selects on the
radii for the operands returned as they are; `ball_intersection_1` computes the values of its
composition in another order (the halving of `interval_to_ball_1` before the selects of the
special states), because GCC 13 duplicated the halving on the path of a constant. The two-limb
forms convert by `ball_to_interval_2` and `interval_to_ball_2`.

```
ball_split_1(c, r) -> (ca, ra, cb, rb)
  h  = prod(r, const 1/2)
  hn = prod(neg(r), const 1/2)                     -h, a product of its own
  g  = sub(r, h)                                   exact
  mg = lt(h, g);  q = select(mg, g, h)             max(h, r - h)
  fr = lt(r, const inf)                            a finite ball
  hs = select(fr, h, 0);  nh = select(fr, hn, 0);  ws = select(fr, q, 0);  cs = select(fr, c, 0)
  (a0, a1) = ball_add_1_full(cs, 0, nh, ws)        the point c plus the ball (-h, q)
  (b0, b1) = ball_add_1_full(cs, 0, hs, ws)
  ca = select(fr, a0, c);  ra = select(fr, a1, r)  the whole line and the empty set: twice, as they are
  cb = select(fr, b0, c);  rb = select(fr, b1, r)
```

*As built (2026-11-20):* the first version wrote `nh = neg(hs)`, the negation of a select whose
first arm is the product `h`, which the generator refuses ([Notation](#notation-and-vocabulary));
$-h$ is its own product, the same value. `ball_split_2` is the same listing with a center of two
limbs and `ball_add_2_full`, the balls of center $\mp h$ made by `make_2`.

*Statement:* four canonical values; for a finite ball, $[c - r, c] \subseteq (c_a, r_a)$ and
$[c, c + r] \subseteq (c_b, r_b)$; the whole line gives the whole line twice (a ball cannot be a
half-line, so splitting it makes no progress), the empty set the empty set twice. *Proof:* the
containment of `ball_add_k_full`, which is proved: the point $c$ plus the ball of center $-h$
and radius $q \ge \max(h, r - h)$ contains $[c - r, c]$. *Not claimed:* that the halves are
inside $X$, nor that their radii are close to $r/2$ when $r$ is near the underflow range: each
has the $H \approx N$ of a ball sum. *Checked:* `enclosure_1.py`. *Proved* (`ball_splits`) in
the IEEE model, `IeeeBallSets.v` and `IeeeBallPredicates2.v`, from precision 2 for one limb and 3
for two.

### The empty set and the whole line

A program that has one special state, the whole space, and no empty set, has to map Kairn's
empty set to its own convention before a test. This is what every function of the interface
returns on the two special values, for `Interval` and for `Ball` alike unless said.

| Function | On the empty set | On the whole line |
|---|---|---|
| `lower()`, `upper()`, `lower_as`, `upper_as` | $+\infty$, $-\infty$ | $-\infty$, $+\infty$ |
| `midpoint()` | a NaN | $0$ |
| `radius()` | a NaN | $+\infty$ |
| `contains(t)` | false | true for a finite $t$; false for $t = \pm\infty$ or a NaN |
| `contains(Y)` | true exactly when $Y$ is empty | true |
| $Y$`.contains(X)` for this $X$ | true | true exactly when $Y$ is the whole line |
| `certainly_positive()`, `certainly_negative()`, `certainly_zero()` | false | false |
| `hull(Y)` | $Y$ | the whole line |
| `intersection(Y)` | the empty set | $Y$ |
| `split()` | the empty set, twice | `Interval`: $[-\infty, 0]$ and $[0, +\infty]$. `Ball`: the whole line, twice |
| `is_empty()`, `is_whole()` (first written `is_entire()`) | true, false | false, true |
| the conversion to the other type | the empty set | the whole line |
| the three-valued comparisons | unknown | unknown |

And this is which values of `T`, given to a constructor, produce the two states:

| Built from | The empty set | The whole line |
|---|---|---|
| `Interval(lo, hi)`, two values of `T`; `Interval(a)` is `Interval(a, a)` | $lo > hi$ | a NaN bound, whatever the other; the same infinity twice, so `Interval(a)` of an infinite `a`; $[-\infty, +\infty]$ |
| a `Ball` from an interval of two `T`, of one limb or two | $lo > hi$ | a NaN bound, whatever the other; an infinite bound of a pair that is not reversed |
| `Ball(c, r)` ([Milestone 1](milestone1.md#values-that-enter-from-the-program), changed on 2026-11-20) | a negative radius, $-\infty$ included | otherwise: a center that is a NaN or infinite; a radius that is $+\infty$ or a NaN |

A NaN from the program never produces the empty set, be it a bound, a center or a radius, and
neither does an infinity given as a point or as both bounds: each says that something failed
upstream, and the answer that is always true is the whole line. What still makes the empty set
is what describes no value: reversed bounds, and a negative radius. The radius of
`Ball(c, r)` was the one exception, from Milestone 1, where a NaN radius is the stored form of
the empty ball; the owner extended the decision about bounds to it on the same day, and
`ball_make_1` and `ball_make_2` were changed and proved again. One consequence: `Ball(X.center(),
X.radius())` of an empty `X` is the whole line, not `X`; a program that wants the empty set
writes `Ball::empty()`.

Three choices in this table are conventions, not consequences. `certainly_positive` is false on
the empty set although "every member is positive" is vacuously true: a query about nothing
answers no, and `is_empty` is the query to make first. The three-valued comparisons answer
*unknown* for the same reason. And the relations of IEEE 1788, [below](#comparisons), keep the
standard's conventions, which are the vacuous ones. For a half-line $[\ell, +\infty]$, which
only an `Interval` can be: `midpoint` is $\Omega$, `radius` is $+\infty$, `split` gives
$[\ell, \Omega]$ and $[\Omega, +\infty]$, and the conversion to a ball gives the whole line.
*As built (2026-11-21):* every row of these tables is what the kernels claim; one case was found
that the split row does not cover: a lower bound of two limbs can lie beyond $\Omega$ (by less
than half a gap of `T`), and then `interval_split_2` splits $[\ell, +\infty]$ at $\ell$ itself,
the midpoint $\Omega$ being outside it.

### Comparisons

`less(X, Y)` and its five siblings return a `Trit`: *yes* when the relation holds for every
member of $X$ and every member of $Y$, *no* when it fails for every pair, *unknown* otherwise.
A kernel returns two masks.

| | yes | no |
|---|---|---|
| `less(X, Y)` | $x_u < y_\ell$ | $x_\ell \ge y_u$ |
| `less_equal(X, Y)` | $x_u \le y_\ell$ | $x_\ell > y_u$ |
| `greater`, `greater_equal` | those of $(Y, X)$ | |
| `equal(X, Y)` | $x_\ell = x_u = y_\ell = y_u$ | $x_u < y_\ell$ or $y_u < x_\ell$ |
| `not_equal(X, Y)` | the *no* of `equal` | the *yes* of `equal` |

Both masks are false when an operand is empty. *Statement (`trit`).* For intervals the masks are
exactly these comparisons of bounds, which are exact for one and two limbs
([Milestone 1](milestone1.md#second-wave-kernels)), so *unknown* is returned exactly when
neither holds. For a `Ball<T, 1>` the bounds are $c \pm r$ and the comparisons are made on exact
pairs: $x_u < y_\ell$ is $r_x + r_y < c_y - c_x$, that is
`lt_2_2(two_sum_ord(rx, ry), two_sum_ord(cy, neg(cx)))`. A comparison that is not strict (the
*no* of `less`, the *yes* of `less_equal`) is `le_2_2` on such pairs *and* a test that the sum
of the radii is finite: two sums that overflow are both the pair $(+\infty, -\infty)$, which
`le_2_2` calls equal, and without the test the mask is wrong (79 of the 36 100 pairs of balls
of the smallest format of `enclosure_1.py`). With the test, *yes* and *no* are always right,
and they are exact unless the sum of the radii and the difference of the centers both overflow;
then the answer is *unknown* (0 to 196 of the 36 000 to 48 000 pairs of a format). For a
`Ball<T, 2>` they are certain, with the difference of the centers by `add_ball_2_2`, bounded
below and above as in `ball_contains_point_2`, and the sum of the radii by `radd`.

**The relations of IEEE 1788** are separate functions on `Interval` that return `bool`, with the
standard's conventions for the empty set: `equal`, `subset`, `less`, `precedes`, `interior`,
`strict_less`, `strict_precedes`, `disjoint`. Two of these names are also those of three-valued
comparisons with another meaning (the standard's `less` is "every member of $X$ is at most some
member of $Y$, and every member of $Y$ at least some member of $X$"), so the relations live in
a namespace of their own, `kairn::rel`. Each is a few comparisons of bounds and, where the
storage of the empty set as $(+\infty, -\infty)$ does not already give the standard's answer
(`interior`, `strict_less`, `strict_precedes`, `disjoint`), a test of emptiness. They are exact.
With $e_x$ for "$X$ is empty":

| Relation | On the stored bounds |
|---|---|
| `equal(X, Y)` | $x_\ell = y_\ell$ and $x_u = y_u$ |
| `subset(X, Y)` | $y_\ell \le x_\ell$ and $x_u \le y_u$ |
| `less(X, Y)` | $x_\ell \le y_\ell$ and $x_u \le y_u$ |
| `precedes(X, Y)` | $x_u \le y_\ell$ |
| `interior(X, Y)` | $e_x$, or ($y_\ell < x_\ell$ or $y_\ell = x_\ell = -\infty$) and ($x_u < y_u$ or $x_u = y_u = +\infty$) |
| `strict_less(X, Y)` | $e_x$ and $e_y$, or neither and ($x_\ell < y_\ell$ or $x_\ell = y_\ell = -\infty$) and ($x_u < y_u$ or $x_u = y_u = +\infty$) |
| `strict_precedes(X, Y)` | $e_x$, or $e_y$, or $x_u < y_\ell$ |
| `disjoint(X, Y)` | $e_x$, or $e_y$, or $x_u < y_\ell$, or $y_u < x_\ell$ |

The first four need no test of emptiness: with the empty set stored as $(+\infty, -\infty)$ the
comparisons already give the standard's answers (two empty sets are `equal` and `less`; the
empty set is a `subset` of everything and `precedes` everything). `equal`, `subset`, `interior`
and `disjoint` are the four relations of IEEE Std 1788.1-2017, and the rows above agree with its
Tables 4.5 and 4.6 entry by entry, the empty operands included. `less`, `precedes`,
`strict_less` and `strict_precedes` are relations of the full standard, IEEE Std 1788-2015,
which the simplified one does not require; their rows are those of the drafts as I read them,
they agree with the public test cases quoted in [IEEE 1788](#ieee-1788), and they are to be
checked against all of those cases before they ship. The relations are not provided for `Ball`,
which has `contains`, the three-valued comparisons, and the conversion to an interval.

*Smallest precision of this section:* that of the kernels composed, at most 4. *IEEE model:*
every kernel of the interface is of the extended domain. *Risk:* low for `Interval` (comparisons
and selects), medium for `Ball<T, 2>` (many compositions, each to be stated).

*As built (2026-11-21).* The three-valued comparisons of intervals and of balls, and the four
relations of IEEE Std 1788.1-2017, are kernels, proved in the IEEE model: `interval_less_k`,
`interval_less_equal_k`, `interval_equal_k` (`trit`, exact); `interval_subset_k`,
`interval_rel_equal_k`, `interval_rel_interior_k`, `interval_rel_disjoint_k` (`certain`, exact,
with the standard's readings of the empty set; `subset` is also `Y.contains(X)`);
`ball_less_k`, `ball_less_equal_k`, `ball_equal_k` (`trit`: for one limb exact when
$r_x + r_y \le \Omega$, which is the half of "exact unless both overflow" that a condition can
state; for two limbs certain, the *yes* of `equal`, both balls the same point, being exact in
fact and not by a claim). `greater`,
`greater_equal` and `not_equal` are the same kernels with the operands or the masks exchanged.
The four relations that only the full standard has, `less`, `precedes`, `strict_less` and
`strict_precedes`, are not kernels of this milestone: their rows above were to be checked against
the cases of ITF1788 first, and those are not in the repository ([question 18](#open-questions)).
No public function and no namespace `kairn::rel` exist yet (the state before the public interface
was completed on 2026-11-21: see the note below). The smallest precisions are 1 for
every kernel of an interval, 2 for the balls of one limb and 3 for those of two, and 1 for the
signs of a ball.

*As built (2026-11-21, the public interface).* The comparisons are the free functions `less`,
`less_equal`, `equal`, `greater`, `greater_equal` and `not_equal`, which return `kairn::Trit`, a
scoped enumeration (`no`, `unknown`, `yes`) that does not convert to `bool`: a program writes
`certainly(less(x, y))` or `possibly(less(x, y))`, compares with an enumerator, or switches on
the answer. Intervals and balls have no comparison operators: `x < y` would be read as a `bool`,
and `==` has two meanings here, the same point and the same set. The relations of IEEE 1788 are
`kairn::ieee1788::equal`, `subset`, `interior` and `disjoint`, which return `bool`; the
namespace is named for the standard, and not `kairn::rel` as written above, so that the name
says whose conventions on the empty set they follow.

## Scaling a ball by a power of two

`ldexp(X, n)` and `half(X)` on a `Ball` multiply every member by $2^n$. When nothing underflows
the result is exact: the center is scaled exactly, the radius is scaled exactly, and nothing is
added. An algorithm that halves a ball many times and counts on the halving being free of error,
such as a subdivision that defers its halvings, can rely on that. Near the underflow range the
ball stays a valid enclosure and the radius grows by what was lost.

```
ball_mul_pow2_2(cx, rx, c) -> (cz, rz)               c a positive power of two
  h          = prod(cx0, c)
  l          = prod(cx1, c)
  (cz0, cz1) = fast_two_sum(h, l)                    the center, as mul_pow2_2
  rr         = prod(rx, c)
  ze         = eq(cx1, 0)
  m          = select(ze, h, l)                      the scaled last nonzero limb
  am         = abs(m)
  bc         = lt(const N, am)
  zc         = eq(cx0, 0)
  ec         = or(bc, zc)                            the center was scaled exactly
  br         = lt(const N, rr)
  zr         = eq(rx, 0)
  er         = or(br, zr)                            the radius was scaled exactly
  ex         = and(ec, er)
  su         = succ(rr)                              above c rx, whatever its scaling lost
  rw         = succ(su)                              at least eta more
  rz         = select(ex, rr, rw)
```

`ball_mul_pow2_1` is the same with one product for the center. `const N` is
`const up(eta/(2*u))`, a normal number. The first version of this listing had one more line
between the two steps, `sw = add(su, const eta)`. It was the only place where a kernel computed
with a subnormal constant, which the generator's tests forbid in the hardware formats
([Notation](#notation-and-vocabulary)), and it was not needed: the second step is at least
$\eta$. The result is never larger than it was, and one step smaller in the subnormal range.

**Statement, real model**, for a normalized $c_x$, $r_x \ge 0$ and $c$ a positive power of two
of the format; from $p = 2$.

- $c_z$ is normalized, and for every $x$ with $\lvert x - c_x\rvert \le r_x$:
  $\lvert c\,x - c_z\rvert \le r_z$.
- **Exact.** If the center is zero or its last nonzero limb times $c$ exceeds $N$ in magnitude,
  and the radius is zero or $c\,r_x$ exceeds $N$, then $c_z = c\,c_x$ and $r_z = c\,r_x$
  exactly: the result *is* $c\,X$. For `double`: `half(X)` is exact when the last nonzero limb
  of the center is above $2^{-1021}$ in magnitude and the radius is zero or above $2^{-1021}$.
  In the claims this is `exact_when` on the `encloses` entry, which states the inclusion in the
  other direction: every member of the output ball is $c$ times a member of the input ball. Its
  conditions are written limb by limb, each limb times $c$ zero or above $N$, which for a
  normalized center is the same condition, because a second limb that is not zero makes the
  first one not zero and larger.
- **Otherwise** $r_z$ is the second number after $\mathrm{RN}(c\,r_x)$. It is more than
  $c\,r_x + \eta$, and at most two steps of the format above $\mathrm{RU}(c\,r_x)$. The first
  step covers a radius whose scaling was rounded: the number after $\mathrm{RN}(y)$ is above
  $y$, for every $y \ge 0$. The second adds at least $\eta$, since no two numbers of the format are
  closer than that, and $\eta$ is the bound of `mul_pow2_2` on what the center lost
  ([Milestone 1](milestone1.md#second-wave-kernels)), half of it per scaled limb. With
  $r_x = 0$ the result is $2\eta$.

**In the IEEE model**, `ball_mul_pow2_k_full` adds the fix-up of
[`ball_scale_k_full`](milestone1.md#ball-kernels): B1 to B4, with the whole line when the scaled
center or radius overflows, and a finite ball when $(\lvert c_x\rvert + r_x)\,c \le
2^{e_{\max}-2}$. `ldexp(X, n)` for a $2^n$ that is not a number of `T` calls the kernel two or
three times, as for a number
([Milestone 1](milestone1.md#scaling-beyond-the-powers-of-two-of-the-format)). For a ball the
composition needs no argument of its own: containment of each step gives containment of the
whole, and exactness of each step exactness of the whole.

*Proof.* The exactness of `mul_pow2_2` under these conditions is `mul_pow2_2_exact`
(`MulPow2.v`), with one step added: a rounded product *above* $N$ comes from an exact product
above $N$ (`round_abs_le`), hence from an exact scaling. When the second limb is not zero its
scaling being above $N$ makes the first limb's so, by `normalized_2_tail_rel`. The other branch
is `mul_pow2_2_correct`'s $\eta$ and two facts about a step: the number after the rounding to
nearest of a nonnegative $y$ is above $y$ (`up_above`, `Directed.v`), and the number after a
number is at least $\eta$ above it, the smallest gap of the format. In the IEEE model the number after
$\Omega$ is $+\infty$, as before. *Checked:* `scaling.py`, every center, radius and power of
two of four formats: containment always, and exactness in every case the statement says; the
two descriptions are in `gen/kernels` now, and `scaling.py` runs them from there (the first
version of this sentence put the script with the generator too).
*Smallest precision:* 2. *Risk: low.* *As built (2026-11-21):* the four kernels are this
listing and its one-limb form, proved in the real model (`BallPow2.v`) and the full forms in the
IEEE model (`IeeeBallPow2.v`), with the claims above, from precision 2; `ldexp` and `half` of a
`Ball` call the full forms, and the composition for a $2^n$ that is not a number of `T` stays the
header's, as in Milestone 1.

*`constexpr`:* yes, by [the rule of the product](#the-two-executions-of-a-product): the only
fused operations are `prod`. The two executions give the same values; a zero limb of the center
can differ in sign.

*Not claimed:* exactness below the stated thresholds even where the scaling happens to be exact
(a center of $4\eta$ halved is exact, and the radius grows all the same); a negative power of
two as `c`.

**Consequence for `BallVector`.** `bv_mul_pow2_k` is the same kernel along the entries, with
`ec` true only when it is for every entry. A `BallVector` kernel whose operations are exact adds
nothing to the radius. The rule of Phase 0, "the radius of a `BallVector` kernel is at least
the entrywise `Ball` radius", is to be read with the `Ball` operation of the same kind, here
`ball_mul_pow2_k`, which adds nothing either.

## Batch kernels

A batch kernel applies a proved kernel along arrays: a sum, a dot product, $a\,x + y$, the
product of two polynomials. Its result is within a bound that depends on the number of terms,
and the library exports that bound as a function, so that a program can use it in its own
analysis. The bound holds for whatever order the additions are made in; that is what lets one
theorem cover the scalar loop and the SIMD loop.

These kernels work on plain arrays of k-numbers, one array per limb. `BallVector` is built on
them, and so can be a set of vectors that Kairn does not have: a program whose polynomial is a
ball with weights (scaled coefficients, integer scales, one radius on the unscaled values) calls
the kernels on its centers and applies its own radius theorem, with Kairn's bounds in it.

In this milestone a batch kernel is a loop of the finite cores of Milestone 1, with one
canonicalization at the end. Nothing in the loop is new arithmetic.

### Folds, the extension of the IR

The IR describes straight-line kernels. A loop is described by one more kind of description,
and nothing else changes:

```
fold:      dot_2
arrays:    x = x0 x1,  y = y0 y1          the arrays read, one array per limb
state:     s = s0 s1                      the accumulator; it starts at zero
step:      s = dot_step_2(s, x, y)        a straight-line kernel: the state and one element of each array
combine:   s = add_2_2(s, s)              a straight-line kernel: two states into one
orders:    sequential, lanes
writes:    (none)                         arrays written, one element per step, for a map
finish:    (none)                         a straight-line kernel on the final state
```

*As built (2026-11-21)*, `gen/kernels/dot_2.fold` (the comment and the source fields left out):

```
fold:          dot_2
arrays:        supplied x = x0 x1, supplied y = y0 y1
state:         s = s0 s1
step:          s = dot_step_2(s, x, y)
combine:       s = add_2_2(s, s)
orders:        sequential, lanes
writes:        none
output:        r = r0 r1
output:        mask flag
finish:        (r, flag) = fold_finish_2(s)
value:         x*y
requires:      canonical x
requires:      canonical y
ensures:       normalized r
ensures:       fold_error r eps=3*u^2/(1-4*u) term=4*u^2 tau=3/2*eta rel=n-1 abs=n-1
ensures:       finite_or_nan r flag=flag
min_precision: 4
```

An array is `stored` or `supplied` (below); every fold that returns a number has a finish,
`fold_finish_k`, which returns the canonical NaN and a false flag when the leading limb of the
final state is not finite; the claim of a fold is `fold_error`, the bound of the theorem below
with the heights of each order. The generator has five more kinds of loop, each a description
of the same file type with fields of its own ([Folds](../architecture.md#folds) and the sections
after it): a *map* (`writes:` an array, a mask as its state, `check:` the finish of an element),
a *fold of maxima* (`norm_upper_k`), a *convolution* (`coefficients:` the fold of each
coefficient, the sequential order only), a *ball vector* (`scalars:`, `record:`, `radius:`) and
the *product of two BallVectors* (`centers:`, `count:`, `bound:`). In all, 44 loops.

- **The step** is an ordinary kernel, with its own listing, model and theorem:
  `dot_step_2(s, x, y)` is `p = mul_2_2(x, y); s = add_2_2(s, p)`.
- **The orders** are the two that are emitted. *Sequential:* the state after element $i$ is the
  step applied to the state after element $i - 1$. *Lanes*, for a width $W$: the first
  $W\lfloor n/W\rfloor$ elements are dealt to $W$ lanes, element $i$ to lane $i \bmod W$; each
  lane is folded sequentially from the zero state; the lane states are combined from lane 0
  upward, $((s_0 \oplus s_1) \oplus s_2) \oplus \dots$; the remaining elements are folded
  sequentially into the result. $W$ is the number of lanes of the packed type: 4 and 8 for AVX2,
  2 and 4 for NEON.
- **In Rocq** the two orders are two functions on lists, defined once in
  `proofs/theories/Folds.v` and used by every fold: `fold_seq step zero xs`, which is
  `fold_left` of the step from the zero state, and `fold_lanes step combine zero W xs`, which
  folds each of the lists that a function `deal W` returns, combines the results by
  `fold_left` of the combination, and folds the remainder into the result. The model that the
  generator writes for a fold has this shape and no other: the state is a tuple of limbs (a
  pair, for two limbs); an element is one entry of every array read, as a tuple (for `dot_2`, a
  pair of pairs); the step and the combination are functions of those tuples, written from
  their kernels' models; and the statement is about `fold_seq` or `fold_lanes` applied to
  them, quantified over the list and, for the lane order, over $W$. A fold in this shape uses
  the theorems below directly: its step is shown equal to the one a theorem names, on every
  state and element, and the fold is rewritten by `fold_seq_ext` or `fold_lanes_ext`. For
  fewer elements than lanes, for one lane and for $W = 0$, `fold_lanes` *is* `fold_seq`
  (`fold_lanes_short`, `fold_lanes_1`, `fold_lanes_0`), so the statement of the lane order
  needs no condition on $n$ and $W$.
- **In C++** the sequential order is a loop over the scalar step, and the lane order a loop over
  the packed step followed by the combination of the lanes and a scalar loop on the remainder.
  The step is inlined in the loop; the loop itself is an ordinary function
  ([Inlining and compile time](#inlining-and-compile-time)).
- **A map** (`axpy`, the centers of a `BallVector` sum) has `writes`: the step also returns one
  element of each written array. The generator checks that a written element is computed from
  the elements read and not from the state, so that it does not depend on the order; the state
  of a map carries flags and maxima only, whose combination (`and`, a maximum) is exact,
  associative and commutative.
- **The interpreter, the line protocol and the oracle** gain arrays: a request gives the
  length, then the limbs; the oracle computes exact sums and judges the bound of the fold as it
  judges an `error` entry.

- **Arrays that the program fills.** [Rule R3](../architecture.md#the-kernel-ir) does not stop
  at an array: a program may store products into an array and pass it to `sum` in the same
  function, and a compiler that inlines the loop and forwards the stores can fuse those
  products into the kernel's first addition. So an array is declared `stored` (a container
  whose elements were written through Kairn, hence by kernels or guarded constructors) or
  `supplied` (a view of the program's own arrays), and for a `supplied` array rule R3 applies
  to the step: a limb that the step *adds* passes through `guard` first. `dot`, `scale` and the
  `x` of `axpy` only multiply their elements and need none; `sum`, and the `y` of `axpy`, need
  one addition per limb. For one limb this is a real cost, and [question 19](#open-questions).
  *As built:* a fold that adds the elements of a supplied array is a fold of its own, named
  `_entry`, whose step guards (`sum_1_entry`, `sum_2_entry`, `sum_fast_2_entry`, `add_k_entry`,
  `sub_k_entry`, `axpy_1_entry`, `axpy_2_entry`, `axpy_2_1_entry`; and, added in stage S1 of
  the operations of the reference library, `sum_abs_1_entry` and `sum_abs_2_entry`, the sums of
  the magnitudes, which have no form on stored arrays), beside the form on stored
  arrays (for `axpy`, a supplied `x` and a stored `y`); `dot_k`, `scale_k`, `mul_pow2_map_k` and
  `conv_k` read supplied arrays, which they only multiply.

*What the generator enforces on a fold:* the step and the combination pass every rule of a
kernel (R1 to R3 among them); the types of the state agree; and, for a fold whose combination
$\oplus$ is an addition (a sum, a dot product, a convolution, the accumulator), the zero state
has with it the four properties that the theorems use as one hypothesis
(`zero_identity`, `Summation.v`):

1. the zero state is valid (for two limbs, the pair $(0, 0)$ is normalized);
2. its value is 0;
3. $0 \oplus x$ has the value of $x$, for every valid $x$;
4. $0 \oplus 0$ *is* the zero state: an equality of states, limb for limb, and not only of
   values.

The first version of this page asked only that the value of $0 \oplus 0$ be zero. That is not
enough. The third property is what makes the first addition of a loop cost nothing, so that
$n$ elements are $n - 1$ rounded additions. The fourth is needed by the lane order with fewer
elements than lanes, where the $W$ states that are combined are all the zero state and the
result must be the state the remainder starts from. A fold names its combination, and the
bundle is a lemma about that kernel, proved once: `add_1_1_zero`, `add_2_2_zero` and
`add_fast_2_2_zero` (`SummationKernels.v`), the last two by computation, from $p = 1$, for a
normalized other operand. A fold whose combination has no such lemma is refused. The dot
product of one limb uses properties 1, 2 and 4 only: its step rounds even from the zero state
([below](#sum-dot-axpy-convolution)).

*Risk:* **medium to high**, and it is generator work, not
proof work: a second printer path for loops in scalar and packed code, and arrays in the
interpreter and in both test tiers. *As built (2026-11-21):* done, the two orders in scalar code
and the lane order in packed code (AVX2 and NEON), for every loop but the convolutions and the
products of BallVectors, which have the sequential order only; the models of the loops are those
of `fold_seq` and `fold_lanes` (`proofs/gen/FoldModel.v`, `IeeeFoldModel.v`).

### Summation over any tree

Whatever the order, a sum of $n$ numbers computed by additions that are each accurate to a
relative $\varepsilon$ is accurate to about $(n - 1)\varepsilon$ times the sum of the
magnitudes. This is Higham's bound for summation
([Higham](phase0/references.md#higham), section 4.2 and Lemma 3.1), which he notes holds for
every ordering; it is stated here over trees so that the instances are computations, not
separate proofs.

**Statement.** Let values have a real number $\mathrm{val}(a)$, a notion of *valid*, and an
addition $\oplus$ such that for valid $a$ and $b$ the sum $a \oplus b$ is valid and

$$\lvert\mathrm{val}(a \oplus b) - (\mathrm{val}\,a + \mathrm{val}\,b)\rvert \le
\varepsilon\,(\lvert\mathrm{val}\,a\rvert + \lvert\mathrm{val}\,b\rvert).$$

Let $t$ be a binary tree whose leaves are valid values $x_1, \dots, x_n$, each node being
$\oplus$ of its two subtrees, and let $h$ be its height, the largest number of additions
between a leaf and the root. Then

$$\Bigl\lvert\mathrm{val}(t) - \sum_i \mathrm{val}\,x_i\Bigr\rvert \le
\bigl((1 + \varepsilon)^h - 1\bigr)\sum_i\lvert\mathrm{val}\,x_i\rvert
\le \gamma_h(\varepsilon)\sum_i\lvert\mathrm{val}\,x_i\rvert ,
\qquad \gamma_m(\varepsilon) = \frac{m\,\varepsilon}{1 - m\,\varepsilon},$$

the second inequality when $h\,\varepsilon < 1$. The value of $t$ is valid, and
$\lvert\mathrm{val}(t)\rvert \le (1 + \varepsilon)^h\sum_i\lvert\mathrm{val}\,x_i\rvert$. Every
tree with $n$ leaves has $h \le n - 1$, so $\gamma_{n-1}(\varepsilon)$ serves for every order
when $(n - 1)\,\varepsilon < 1$.

**The two forms.** The bound with the power, $(1 + \varepsilon)^h - 1$, holds with no
hypothesis on $n$. The bound with $\gamma$ is defined only while its denominator is positive,
and every statement with a $\gamma$ on this page carries that as an explicit hypothesis:
$(n - 1)\,\varepsilon_+ < 1$ for a sum of $n$ terms, $n \cdot 4u^2 < 1$ for `dot_2`, and
$n\,\tfrac{u}{1+u} < 1$ for `dot_1`. The exported bounds test a stronger condition themselves
([below](#the-bound-as-a-function-of-n)).

**What it needs of the addition** is the displayed inequality and nothing else: no order, no
tie rule, no statement about underflow. It asks for an error relative to the *operands*, which
is weaker than an error relative to the exact sum, since
$\lvert a + b\rvert \le \lvert a\rvert + \lvert b\rvert$; so it applies to the fast addition as
well.

| Addition | Valid | $\varepsilon$ | From |
|---|---|---|---|
| `add_1_1` | a number of the format | $\dfrac{u}{1+u}$ | `add_1_1_correct`, $p \ge 1$ |
| `add_2_2` | a normalized pair | $\dfrac{3u^2}{1-4u}$ | `add_2_2_correct`, $p \ge 3$ |
| `add_fast_2_2` | a normalized pair | $3u^2$ | `add_fast_2_2_correct`, $p \ge 2$; its bound is already in this form |

**The orders emitted.** A fold starts from the zero state, and each of the three additions with
a zero operand returns the other operand exactly (property 3 of the
[zero state](#folds-the-extension-of-the-ir); for `add_2_2`, also checked on the normalized
pairs of three formats, all of them or 4 000). So the zero state is not a leaf, and both orders
are trees over the $n$ elements:

- the sequential order, for $n \ge 1$, has height $n - 1$ (`fold_seq_tree`);
- the lane order, for $n \ge W \ge 1$, has height
  $\lfloor n/W\rfloor + (W - 1) + (n \bmod W) - 1$: the additions inside a lane, those that
  combine the $W$ lanes, and the remainder (`fold_lanes_tree`). It is at most $n - 1$
  (`lanes_height_le`);
- for $n < W$, and for $W = 0$, the lane order is the sequential order
  (`fold_lanes_short`, which uses property 4, and `fold_lanes_0`).

Hence one bound for both, with $h = n - 1$, for every $W$ and every $n$: `fold_seq_sum` and
`fold_lanes_sum`, and with the exact height of the lane order `fold_lanes_sum_height`.

*Proof.* By induction on the tree, in real numbers: with $S$ the sum of the magnitudes of the
leaves of a subtree, its error is at most $((1+\varepsilon)^h - 1)S$ and its value at most
$(1+\varepsilon)^h S$ in magnitude; a node adds $\varepsilon$ times the magnitudes of its two
computed operands. Then $(1+\varepsilon)^h \le 1/(1 - h\varepsilon)$ by induction on $h$.
Nothing floating-point is in it; the instances are the three theorems of the table.

**Proved**, in `proofs/theories/Summation.v` and `SummationKernels.v`: the theorem is
`tree_sum`; the closed form is `pow_minus_1_le_gamma`, and $h \le n - 1$ is
`height_le_leaves`; the three rows of the table are `add_1_1_adds`, `add_2_2_adds` and
`add_fast_2_2_adds`; the two orders are the theorems just named, and in closed form
`fold_seq_sum_gamma` and `fold_lanes_sum_gamma`. The theorem has two more general forms, which
the dot products use: leaves that are themselves approximations (`tree_sum_approx`), and an
absolute error at an addition, either the same at every addition (`tree_sum_tau`) or one that
only an operand which is not the result of an addition brings (`tree_sum_weighted`).
*Checked:* `batch.py`, sequential, lane and random trees of 2 to 14 terms with cancellation, at
four to six bits: the largest error was 1.000 of the bound for one limb (the bound is attained)
and 0.21 to 0.28 for two limbs. *Risk:* none left in the theorem; what remains is that a
generated fold has the shape these theorems are stated for.

### sum, dot, axpy, convolution

| Fold | Reads | Step, per element | Combination | Returns | Bound |
|---|---|---|---|---|---|
| `sum_k` | $x$ | $s \leftarrow s \oplus x$ | $\oplus$ | a k-number | `sum(n)` |
| `dot_k` | $x$, $y$ | $s \leftarrow s \oplus (x \otimes y)$; for one limb, `s = fma(x, y, s)` | $\oplus$ | a k-number | `dot(n)` |
| `axpy_k` | $x$, $y$, and a scalar $a$ | $z \leftarrow (x \otimes a) \oplus y$ | flags | the array $z$ | `axpy` |
| `add_k`, `sub_k`, `scale_k`, `mul_pow2_k` | | the scalar operation | flags | an array | that of the operation |
| `conv_k` | $a$ of length $n_a$, $b$ of length $n_b$ | coefficient $j$ is the `dot` of the $a_i$ and $b_{j-i}$, in increasing $i$ | flags | $n_a + n_b - 1$ coefficients | `dot(min(n_a, n_b))`, per coefficient |
| `norm_upper_k` | $x$ | $m \leftarrow \max(m, \lvert x_0\rvert)$ | $\max$ | `succ(m)` for two limbs, $m$ for one | exact, [below](#ballvector) |

$\oplus$ and $\otimes$ are `add_2_2` and `mul_2_2` (the finite cores), `mul_2_1` when the scalar
of `axpy` or `scale` is a `T`, and the operations of `T` for one limb.

*As built (2026-11-21)*, the loops of this table in `gen/kernels/`, all proved in both models:

| Loop | Step | Orders | Claim | $p \ge$ |
|---|---|---|---|---|
| `sum_1`, `sum_1_entry` | `add_1_1`, `sum_entry_step_1` | sequential, lanes | `fold_error`, $\varepsilon = \tfrac{u}{1+u}$, height $n - 1$ | 1 |
| `sum_2`, `sum_2_entry` | `add_2_2`, `sum_entry_step_2` | sequential, lanes | `normalized`; `fold_error`, $\varepsilon = \tfrac{3u^2}{1-4u}$, height $n - 1$ | 3 |
| `sum_fast_2`, `sum_fast_2_entry` | `add_fast_2_2`, `sum_fast_entry_step_2` | sequential, lanes | `normalized`; `fold_error`, $\varepsilon = 3u^2$, height $n - 1$ | 2 |
| `sum_abs_1_entry` (S1) | `sum_abs_entry_step_1` | sequential, lanes | `fold_error` of `abs(x)`, $\varepsilon = \tfrac{u}{1+u}$, height $n - 1$ | 1 |
| `sum_abs_2_entry` (S1) | `sum_abs_entry_step_2` | sequential, lanes | `normalized`; `fold_error` of `abs(x)`, $\varepsilon = \tfrac{3u^2}{1-4u}$, height $n - 1$ | 3 |
| `dot_1` | `dot_step_1` | sequential, lanes | `fold_error`, heights $n$ and $n - 1$, $\tau = \tfrac12\eta$ | 1 |
| `dot_2` | `dot_step_2` | sequential, lanes | `normalized`; `fold_error`, $4u^2$ and $\tau = \tfrac32\eta$ | 4 |
| `add_1`, `add_1_entry`, `sub_1`, `sub_1_entry` | `add_1_1`, `sub_1_1` and their entry steps | sequential, lanes | `entries` | 1 |
| `add_2`, `add_2_entry`, `sub_2`, `sub_2_entry` | `add_2_2`, `sub_2_2` and their entry steps | sequential, lanes | `entries` | 3 |
| `axpy_1`, `axpy_1_entry` | `axpy_step_1`, `axpy_entry_step_1` | sequential, lanes | `entries` | 1 |
| `axpy_2_1`, `axpy_2_1_entry` (a scalar `T`) | `axpy_step_2_1`, `axpy_entry_step_2_1` | sequential, lanes | `entries` | 3 |
| `axpy_2`, `axpy_2_entry` | `axpy_step_2`, `axpy_entry_step_2` | sequential, lanes | `entries` | 4 |
| `scale_1`, `scale_2` | `scale_step_k` | sequential, lanes | `entries` | 1, 2 |
| `mul_pow2_map_1`, `mul_pow2_map_2` (first named `mul_pow2_k`) | `mul_pow2_step_k` | sequential, lanes | `entries` | 1, 2 |
| `conv_1`, `conv_2` | the coefficients of `dot_1`, `dot_2` | sequential | `coefficients` | 1, 4 |
| `norm_upper_1`, `norm_upper_2` | `norm_step_k`, combined by `norm_combine` | sequential, lanes | `upper` over `max`, steps 0 and 1 | 1 |

Every one has `finite_or_nan` with its flag, in the extended domain: the flag is true exactly when
every result is finite, and a result that is not finite is the canonical NaN. The claim `entries`
of a map is that every element written satisfies the claims of the step; for the steps of `axpy`
that is an error relative to the terms (the form `T`), $\lvert z - (a x + y)\rvert \le c\,u^k
(\lvert a x\rvert + \lvert y\rvert) + t\,\eta$, the exported form named below.

**Statement of `sum_k`.** If every $x_i$ is valid and the result is finite, the result is valid
(normalized, for two limbs) and

$$\Bigl\lvert s - \sum_i x_i\Bigr\rvert \le
\bigl((1 + \varepsilon_+)^{n-1} - 1\bigr)\sum_i\lvert x_i\rvert
\le \gamma_{n-1}(\varepsilon_+)\sum_i\lvert x_i\rvert ,$$

the second inequality when $(n - 1)\,\varepsilon_+ < 1$, in both orders and for every width.
There is no underflow term. *Proved in the real model*, where nothing overflows:
`fold_seq_sum` and `fold_lanes_sum` with the addition of the fold, and in closed form
`sum_1_seq`, `sum_1_lanes`, `sum_2_seq`, `sum_2_lanes`, and `sum_fast_2_seq`,
`sum_fast_2_lanes` for the fast addition.

**Statement of `dot_2`.** With $\varepsilon_\times = 4u^2$ and $\tau = \tfrac32\eta$ the two
constants of the bound of `mul_2_2`, and $h$ the height of the order:

$$\Bigl\lvert s - \sum_i x_i y_i\Bigr\rvert \le
\bigl((1 + \varepsilon_\times)(1 + \varepsilon_+)^h - 1\bigr)\sum_i\lvert x_i y_i\rvert
+ (1 + \varepsilon_+)^h\,n\,\tau .$$

Each product is off by $\varepsilon_\times\lvert x_i y_i\rvert + \tau$, and the additions that
follow scale every term, the underflow terms included, by at most $(1 + \varepsilon_+)^h$. The
first factor is at most $\gamma_n(\varepsilon_\times)$ when $n \cdot 4u^2 < 1$, because
$\varepsilon_+ \le \varepsilon_\times$ from $p = 4$; this is the form of
[Operations](phase0/operations.md#batch-kernels). *Proved in the real model:* for any tree,
with its height, `tree_sum_approx`; for the two orders, with $h = n - 1$, `dot_2_seq` and
`dot_2_lanes`, and in closed form `dot_2_seq_gamma` and `dot_2_lanes_gamma`.

**Statement of `dot_1`.** For one limb the step is one fused operation,
$s \leftarrow \mathrm{RN}(x_i y_i + s)$: no product is computed, and the step is the addition
of the state and of the exact product, which in general is not a number of the format. With
$\varepsilon = \tfrac{u}{1+u}$, in both orders and for every width:

$$\Bigl\lvert s - \sum_i x_i y_i\Bigr\rvert \le
\bigl((1 + \varepsilon)^n - 1\bigr)\sum_i\lvert x_i y_i\rvert
+ (1 + \varepsilon)^{n-1}\,n\,\tfrac12\eta ,$$

and the first factor is at most $\gamma_n(\varepsilon)$ when $n\,\varepsilon < 1$. Nothing is
assumed of the $x_i$ and $y_i$: the theorem is about any real numbers. Three things differ
from two limbs. The step rounds even from the zero state, so $n$ terms are $n$ rounded
additions and the exponent is $n$, not $n - 1$. The term in $\eta$ is charged to the
*operands* that are not numbers of the format, of which there are $n$, the exact products, and
not to the additions: an addition of two numbers of the format, as the $W - 1$ that combine the
lanes are, has no absolute error at all. Charged per addition it would be
$(n + W - 1)\,\tfrac12\eta$ in the lane order, which is more than the statement of the exported
bound for $n$ terms promises to cover. And each of those terms is scaled by at most
$(1 + \varepsilon)^{n-1}$, one factor less than the relative part. *Proved in the real model:*
`dot_1_seq` and `dot_1_lanes`, from `tree_sum_weighted`; in closed form `dot_1_seq_gamma` and
`dot_1_lanes_gamma`.

`bound_dot_1(n)`, [below](#the-bound-as-a-function-of-n), covers it: its $g$ is at least
$\gamma_n(\varepsilon)$, which is at least $(1 + \varepsilon)^n - 1$, and its $t$ is at least
$n\,\tfrac12\eta\,(1 + g) \ge (1 + \varepsilon)^n\,n\,\tfrac12\eta$, which is more than the
second term.

**Statement of `axpy_k`**, per entry, from the two kernels composed:
$\lvert z_i - (a x_i + y_i)\rvert \le \varepsilon_+\lvert a x_i + y_i\rvert +
(1 + \varepsilon_+)(\varepsilon_\times\lvert a x_i\rvert + \tau)$, exported in the form relative
to the operands, $\mathrm{unit}\cdot(\lvert a x_i\rvert + \lvert y_i\rvert) + \mathrm{tiny}$.

**Statement of `conv_k`.** Coefficient $j$ satisfies the statement of `dot` for its own terms;
the largest number of terms of a coefficient is $\min(n_a, n_b)$.

*Proof.* The tree theorem with the leaves $x_i \otimes y_i$, and the triangle inequality.
**Proved** for `sum_k` and `dot_k`, in `proofs/theories/SummationKernels.v`, by the theorems
named with each statement. What they are about is the two functions on lists of
[Folds](#folds-the-extension-of-the-ir) applied to the steps `add22`, `dot_step_2` and
`dot_step_1` that the file defines from the models of `add_2_2`, `mul_2_2` and `add_1_1`. Not
yet proved, because the generator has no folds yet: that the model generated for a fold is
that function of that step; the statements in the IEEE model, with the flag
([below](#sum-dot-axpy-convolution), "When something is not finite"); and `axpy_k`, `conv_k`
and the maps, which follow from the theorems of their kernels entry by entry. *As built
(2026-11-21):* all of it is proved against the generated statements, for every length and every
number of lanes: the sums and dot products in `FoldSums.v` and `IeeeFolds.v`, the maps in
`FoldMaps.v` and `IeeeFoldMaps.v`, the convolutions in `FoldConv.v` and `IeeeFoldConv.v`, the
folds of maxima in `FoldNorm.v` and `IeeeFoldNorm.v`.
*Checked:* `batch.py`: 2 500 dot products of two limbs per format in four orders, with operands
down to the underflow range, at most 0.72 of the bound; and 4 000 fused dot products of one
limb per format, of up to 12 terms, in the sequential order and with 2, 4 and 8 lanes as
`Folds.v` defines them: the largest error was 0.94 to 0.99 of the proved bound, and 0.46 to
0.53 of the exported one (`results/batch.txt`; the first version of this sentence said 0.56 to
0.66). A term of $\tfrac12\eta$ per rounded addition, the additions that
combine the lanes included, exceeded what the statement of `bound_dot_1` promises in 173 of
the 11 259 runs in a lane order; it never exceeded the values that the listing returns, whose
constants have room. *Smallest precision:* that
of the kernels: 1 for one limb, 3 for the sums of two limbs, 4 for the dot product of two limbs
(2 for a sum with the fast addition). *Risk: low* for the statements; the risk is the fold.

**When something is not finite.** The loop runs the finite cores, so
[D5](phase0/decisions.md#d5-non-finite-results) applies in its batch form: a result is finite
and within its bound, or it is not finite. For a fold of additions and products, a finite
leading limb of the final state means that every state before it was finite: the leading limb
of every operand of a core reaches the leading limb of its result through operations that keep
a NaN and turn an infinity into an infinity or a NaN, which is the cone rule; so the bridge of
Milestone 1 applies step by step. Every batch function returns its value with a flag:

- a function that returns a number returns the canonical NaN, $(\mathrm{NaN}, \mathrm{NaN})$, and
  `finite = false`, when the leading limb of the final state is not finite. Which infinity an
  IEEE sum of the operands would have given is not computed; this is the "not finite, which
  value is unspecified" of D5, made a definite value;
- a function that writes an array accumulates the test of each written leading limb in a mask
  of its state; when the mask is false at the end, a second pass makes every element that is
  not finite a canonical NaN, and `finite = false`. `norm_upper_k` carries such a mask too: a
  maximum computed by comparisons would otherwise lose a NaN.

In both cases an operand that is not finite, or any overflow, gives `finite = false`, and
`finite = true` means that every result is finite, valid, and within its bound.

### The bound as a function of n

A program that used to write $n\,u$ in its own error analysis cannot write $n \cdot 3u^2/(1-4u)$
exactly in floating point: Kairn's units are not powers of two. So the bound is a function,
`traits<X>::sum(n)` and `traits<X>::dot(n)`, whose result is a number of `T` that is certainly
at least the real bound. It is a generated kernel with a proved statement, like every other
bound in the library.

```
bound_sum_2(m) -> (g, ok)                          m: the number of additions on a path
  a  = prod(m, const up((1+u)*(unit(add_2_2)+eta/2)))       a  >= m eps
  aa = prod(m, const up((1+u)^2*(unit(add_2_2)+eta)))       aa >= (1+u)(m eps + eta/2)
  d  = prod(a, const up(2))                                 2a, exact; a product, not a + a (below)
  w  = add(d, const up(1+2*u))                              >= 1 + 2a   (for a <= 1/2)
  g  = prod(aa, w)                                          >= m eps (1 + 2 m eps)
  ok = le(a, const up(1/4))

bound_dot_2(m) -> (g, t, ok)                       m: the number of terms
  the five lines of bound_sum_2, with unit(mul_2_2)
  tm = prod(m, const up((1+u)^2*(tiny(mul_2_2)+eta)+eta/(2*u)))   >= (1+u)(m tiny + eta/2)
  wg = add(g, const up(1+2*u))                              >= 1 + g    (for g <= 1)
  t  = prod(tm, wg)                                         >= m tiny (1 + g)
  oa = le(a, const up(1/4));  ob = le(g, const up(1));  ok = and(oa, ob)
```

Two lines are not what a first draft of this page wrote. $2a$ is a product by the constant 2 and
not `add(a, a)`: GCC 13 with contraction allowed rewrites $a + a$ as $a \cdot 2$ and fuses it into
the addition that follows, so the generator refuses a value added to itself (rule R1), and the
product, which it keeps opaque, has the same value. And the constant of `tm` holds the smallest
normal number, $\eta/(2u)$, in addition to what the bound needs: without it the constant would be
a small multiple of $\eta$, a subnormal number, which
[no listing computes with](#notation-and-vocabulary). It makes $t$ larger by about
$m\,\tfrac{\eta}{2u}\,(1 + g)$, which the statement allows, since $t$ is only bounded from below.

**Statement, real model**, for a number $m$ of the format that is zero or at least 1, in a
format that contains $\tfrac12$; from the precision of the kernel named.

- `bound_sum_2`: if `ok`, then $m\,\varepsilon_+ \le \tfrac12$ and
  $g \ge \gamma_m(\varepsilon_+)$.
- `bound_dot_2`: if `ok`, then $g \ge \gamma_m(\varepsilon_\times) \ge
  (1 + \varepsilon_\times)(1 + \varepsilon_+)^{m-1} - 1$ and
  $t \ge m\,\tau\,(1 + g) \ge (1 + \varepsilon_+)^{m-1}\,m\,\tau$: the two terms of the statement
  of `dot` for $m$ terms in any order. (It uses $\varepsilon_\times \ge \varepsilon_+$, which
  holds from $p = 4$.)

When `ok` is true is not part of the theorem; it is a fact about each format, computed from its
constants. In `binary64` and `binary32` it is true for every $m$ with
$m\,\varepsilon \le 0.24$, and in the toy formats of `batch.py` it was true up to
$m\,\varepsilon \le \tfrac15$.

The same two listings with the constants of `add_1_1` and `mul_1_1` are `bound_sum_1` and
`bound_dot_1`. For one limb $\varepsilon_\times = \varepsilon_+ = \varepsilon = \tfrac{u}{1+u}$
and $\tau = \tfrac12\eta$, and the statement of `bound_dot_1` is: if `ok`, then
$g \ge \gamma_m(\varepsilon) \ge (1 + \varepsilon)^m - 1$ and
$t \ge m\,\tfrac12\eta\,(1 + g) \ge (1 + \varepsilon)^{m-1}\,m\,\tfrac12\eta$, the two terms of
the statement of [`dot_1`](#sum-dot-axpy-convolution) for $m$ terms. The first chain is
`pow_minus_1_le_gamma`; the second holds because $1 + g \ge (1 + \varepsilon)^m$.

*Proof.* $\gamma_m(\varepsilon) \le m\varepsilon(1 + 2m\varepsilon)$ when
$m\varepsilon \le \tfrac12$, which avoids a division; this lemma is proved (`gamma_le_poly`,
`Summation.v`), and so are the statements of the four kernels (`BoundKernels.v`). A rounding to nearest of a nonnegative
product is at least the product divided by $1 + u$, less $\tfrac12\eta$ (`rnd_lower`, `Ball2.v`),
and each constant carries the factor and the term that this costs, using $m \ge 1$; a sum of
nonnegative numbers loses only the factor. $a \ge m\varepsilon$ makes the test on $a$ a test on
$m\varepsilon$. *Checked:* `batch.py`: for every count up to $2^{52}$ of a list in `binary64`
and up to $2^{23}$ in `binary32`, and in three toy formats, $g$ and $t$ are at least the exact
rationals; in `binary64` $g$ exceeds $\gamma_m$ by at most $8.7 \cdot 10^{-16}$ of it, in
`binary32` by $4.7 \cdot 10^{-7}$. For those counts $m\varepsilon$ is tiny; in general $g$ is
about $(1 + 2x)(1 - x)$ times $\gamma_m$ with $x = m\varepsilon$, which is $1.125$ at
$x = \tfrac14$. `bound_dot_1` was run the same way, as the description
`bound_dot_1.kernel`: for every count it accepts, $g$ and $t$ satisfy its statement, in
`binary64` up to $3 \cdot 2^{49}$ terms and in `binary32` up to $3 \cdot 2^{20}$ (it refuses
$2^{51}$ and $2^{22}$, where $m\,u = \tfrac14$), and in six toy formats, where it
accepts 15 terms at six bits and none but zero at one and two bits; the two terms of the
statement of `dot_1` were compared with it directly up to 1 000 terms.
*Smallest precision:* 3 and 4, and 1 for the kernels of one limb. *Risk: low.*

**In the header.** `traits<X>::sum(n)` calls `bound_sum_k` with $m = n - 1$ converted to `T`,
and `dot(n)` calls `bound_dot_k` with $m = n$; a conversion that is not exact (possible for
`float` beyond $2^{24}$) is followed by one step up. When `ok` is false the bound is $+\infty$,
which claims nothing: for a `double` of two limbs that needs more than $2^{102}$ terms, for a
`float` of one limb more than about four million. The functions are `constexpr`, because the
kernels contain no fused operation but `prod`
([the two executions of a product](#the-two-executions-of-a-product)); in a constant expression
a false `ok` is a compile error with a message, which is the precondition "checked at compile
time when $n$ is a constant". `traits<X>::axpy` is a constant, like the bounds of Milestone 1.
A bound of the sum for a known height, `sum_height(h)`, is the same kernel and is offered for an
order that the program knows. *State on 2026-11-21:* the four kernels are generated and proved
(`BoundKernels.v`), and no public function calls them yet (`KAIRN_NOT_PUBLIC_YET` of
`tests/CMakeLists.txt`): this paragraph is the design of their header. *Since (2026-11-22):* `kairn::traits<X>::sum(n)`,
`sum_height(h)` and `dot(n)` call them ([Functions on arrays](../../reference/batch.md)).

*Not claimed:* the smallest number of `T` above the real bound; a bound when
$n\varepsilon$ exceeds about $\tfrac14$, where it would be a third of the sum of magnitudes
anyway.
Computing it exactly in integer arithmetic instead is [question 4](#open-questions).

### The accumulator

`Accumulator<T, k>` is the state of `sum_k` and `dot_k` given to the program, for loops that
Kairn does not provide (a product of polynomials over several indices, for example). It holds
the running k-number $s$, a running sum $a$ in `T` of the magnitudes of the leading limbs of
what was added, and the count $n$.

| Operation | Kernel | Does |
|---|---|---|
| `acc.add(x)` | `acc_add_k` | $s \leftarrow s \oplus x$, `a = add(a, abs(x0))` |
| `acc.add_product(x, y)` | `acc_mul_k` | $s \leftarrow s \oplus (x \otimes y)$, `a = fma(abs(x0), abs(y0), a)` |
| `acc.merge(other)` | `acc_merge_k` | $s \leftarrow s \oplus s'$, `a = add(a, a')`, $n \leftarrow n + n'$ |
| `acc.sum()` | | $s$, canonical, with the flag |
| `acc.error_bound()` | `acc_radius_k`, `bound_dot_k` | a `T` that is at least the bound of `dot` for what was added |
| `acc.ball()` | the constructor of `Ball` | the ball of center $s$ and that radius: it contains the exact sum |

*Statement.* After any sequence of `add`, `add_product` and `merge` with valid operands, if $s$
is finite then $\lvert s - \Sigma\rvert \le$ `error_bound()`, where $\Sigma$ is the exact sum of
the numbers and products added. The order is whatever the program did; a merge is a node of the
tree. The radius is computed from $a$: the terms satisfy
$\sum_i\lvert x_i y_i\rvert \le (1+u)^{n+2}\,(a + \tfrac12 n\eta)$, by the leading limbs
($\lvert x\rvert \le (1+u)\lvert x_0\rvert$) and $n$ roundings of nonnegative values.
*Checked:* `batch.py` asserts that inequality on every dot product it runs. *Proof:* the tree
theorem and `chain_step` (`Ball2.v`); `acc_radius_k` has the form of
[`conv_radius`](#ballvector). *Risk: medium*: three kernels and a class, none of them hard.

*As built (2026-11-21).* The eight kernels are generated and proved (`AccKernels.v`,
`IeeeAccKernels.v`): `acc_add_k` (the element guarded, rule R3), `acc_mul_k` (`t = fma(x, y, s)`
for one limb, `dot_step_2` for two) and `acc_merge_k` claim what `add_1_1`, `add_2_2` or the step
of `dot_k` claims of the running sum, and `rounded b nearest` of the sum of magnitudes with a value
of its own (`a+abs(x)`, `a+abs(x[0])*abs(y[0])`, `a+c`), read where $b$ is finite. The page gave
`acc_radius_k` no listing; this one was proposed and checked by `accumulator.py`:

```
acc_radius_1(a, m, g, t) -> (r, ok)                  acc_radius_2: the same, with the (g, t) of bound_dot_2
  q  = prod(m, const up((1+u)*u+eta/(2*u)))          >= m u
  d  = prod(q, const up(2))                          2q, exact
  w  = fma(q, d, q)                                  >= q + 2q^2
  c  = fma(m, const N, a)                            >= a + m eta/2
  e  = fma(c, w, c);  f = prod(e, g);  s = add(f, t)
  r  = fma(s, const up((1+u)^8), const up((1+u)^7*eta/2+eta/(2*u)))
  oq = le(d, const up(1))                            m u <= 1/2
  z  = sub(a, a);  fa = eq(z, z)                     a is finite
  ok = and(oq, fa)
```

Its claim: when `ok`, $m u \le \tfrac12$ and
$r \ge (1+u)^2 g\,(1 + m u + 2 m^2 u^2)(a + \tfrac12 m\eta) + t$. What is proved of the class
(`Accumulator.v`, `IeeeAccumulator.v`), more precise than the statement above: for every
history of `add`, `add_product` and `merge`, a merge being a node of the tree, with elements that
are numbers of the format (normalized pairs for two limbs), with $(g, t, ok)$ =
`bound_dot_k(m)` and $(r, ok')$ = `acc_radius_k(a, m, g, t)` for a count $m$ of `T` that is $0$ or
at least $1$ and at least $n$: if `ok` and `ok'` are true (and, in the IEEE model, the running sum
and the radius are finite), then $\lvert s - \Sigma\rvert \le g\sum\lvert x_i y_i\rvert + t \le r$.
The inequality on the magnitudes has the exponent $n$ for one limb, where the magnitudes are those
of the terms, and $n + 2$ for two: $\sum_i\lvert x_i y_i\rvert \le (1+u)^n(a + \tfrac12 n\eta)$
and $(1+u)^{n+2}(a + \tfrac12 n\eta)$. From precision 2 for one limb and 4 for two, in a format
that contains $\tfrac12$. *Not machine-checked:* the count, an integer of the header, and its
conversion to `T` (a count of `T` at least $n$ is what the theorem asks), the whole line that the
header returns when a mask is false, and that the header calls the kernels in this way. No public
`Accumulator` exists on this tree yet. `accumulator.py` asserts the inequality on the magnitudes
(A1), the claim of the radius (A2), the chain with `bound_dot_k` (A3), and that `ok` is false for
a sum of magnitudes that is $+\infty$ or a NaN (A5).

*Not claimed, and left for later:* an accumulator that keeps unnormalized limbs and normalizes
once at the end (the "fused" loop of the [brief](brief.md)). Its statement would be that of
the cascaded summation of [ORO05](phase0/references.md#oro05), an error near
$\gamma_n(u)^2\sum\lvert x_i\rvert$ plus one rounding; I do not see its proof in the present
framework clearly enough to state it as a target ([question 12](#open-questions)).

## BallVector

A `BallVector` is $N$ centers and one radius: the set of vectors each of whose entries is within
the radius of its center. Every operation returns a `BallVector` that contains the exact result
for every member of its operands. It costs one kernel per entry and a few operations of `T` for
the radius, where $N$ balls would cost a radius per entry.

**Values.** `BallVector<T, k, N>` holds $N$ k-numbers and one `T`; `BallVectorView<T, k>` holds
pointers to the limb arrays of a run-time length and a reference to the radius. A value is
*canonical* when it is a finite ball (every center finite, and normalized for two limbs; the
radius finite and nonnegative) or the **whole space**: every center zero and the radius
$+\infty$. There is no empty state ([question 7](#open-questions)); a constructor given a
radius that is negative or a NaN, or a center that is not finite, returns the whole space.
*As built (2026-11-21):* also a radius of $+\infty$, which is not finite. The constructors are ball
vectors of their own, `bv_make_1` and `bv_make_2` (the page gave no listing; they were proposed
in `experiments/milestone2/kernels/` and checked by `ballvector.py`), with the claim
`makes_ball_vector`: the result is canonical, and it is the whole space exactly when the radius
given is negative, a NaN or $+\infty$, or the leading limb of a center is not finite; otherwise the
centers and the radius given, as values. `bv_make_1` guards the centers and the radius, values of
the program; `bv_make_2` takes its centers as `Expansion<T, 2>`, canonical. No public
`BallVector` exists on this tree yet: the kernels are generated and proved, and their header is
to come.

**What is stated of a kernel**, in the IEEE model, for canonical operands:

- **V1.** The result is canonical.
- **V2. Containment**, in every case: for every member $x$ of $X$ and $y$ of $Y$,
  $f(x, y)$ is a member of $Z$. The whole space contains everything.
- **V3.** If the result is a finite ball, every operand is one, the centers are those of the
  fold on the centers, and the radius is the formula of the table.
- **V4.** The result is a finite ball when every operand is and no member of the exact result,
  entry by entry, exceeds a stated fraction of the overflow threshold in magnitude. For the
  sums, the differences, the scalings and `axpy` it is the fraction of the entrywise `Ball`
  operation ([B4](milestone1.md#when-the-result-is-a-finite-ball)). For the product of
  polynomials it is to be fixed by the proof: `conv_radius` has larger constants in formats of
  few bits, as `ball_mul_1` had. *Fixed by the proof, 2026-11-21:*
  [below](#the-product-of-polynomials). V4 as written here was false in two cases: see the note
  after the next paragraph.

Every kernel also returns the flag `finite`, true exactly when the result is a finite ball. When
it is false the centers are set to zero in a second pass.

*As built (2026-11-21): V4 as first written is false in two cases, and is claimed with two
changes* (the claim `encloses_entries`, [Ball vectors](../architecture.md#ball-vectors)). For a
vector of length zero the conditions on the entries say nothing, and a radius computed from radii
near the overflow threshold alone can overflow (`bv_add_radius_k` of two radii of about
$\Omega/2$): V4 is claimed for every length, $0$ included, with a condition on the radii of its
own, `radii_when` ($r_x + r_y$ for the sums and the differences, $\lvert a\rvert r_x$ for the
scaling, $c\,r_x$ for the scaling by a power of two, each within $2^{e_{\max}-2}$), which the
condition of any entry implies. And at precision 1 a constant of `bv_add_radius_1` and
`bv_scale_radius_1`, $\mathrm{up}((1+u)^3)$, is $2^{e_{\max}}$ in the smallest format, so that
one entry $(+0, +0)$ with radii $+0$ gives the whole space: V4 of `bv_add_1`, `bv_sub_1` and
`bv_scale_1` is claimed from precision 2 (`finite_from=2`), their other clauses from 1. V4 is
claimed in the formats of the statements ([Notation](#notation-and-vocabulary)). The
fractions are those of the entrywise `Ball` operations, as first written: a quarter of the
overflow threshold for each, the negation's condition being met by every finite operand. The
smallest precisions: `bv_neg_k`, `bv_make_k`, `bv_add_1`, `bv_sub_1`, `bv_scale_1` 1;
`bv_scale_2`, `bv_mul_pow2_k` 2; `bv_add_2`, `bv_sub_2` 3; `bv_conv_k` 4. Every kernel is proved
in both models, in both orders (`BvReal.v`, `BvNegMake.v`, `BvPow2.v`, `BvConv.v`, and
`IeeeBv.v`, `IeeeBvNegMake.v`, `IeeeBvPow2.v`, `IeeeBvConvFinite.v`, `IeeeBvConvFinite2.v`):
every one of these loops, that is; their radius kernels (`bv_add_radius_k`, `bv_scale_radius_k`,
`bv_neg_radius`, `bv_make_radius`, `conv_radius`) are stated in the real model only, and
`bv_mul_pow2_radius` has in the IEEE model only the theorems of the two executions of a product
(the state at the end of the milestone, at the top of this page; noted on 2026-11-21).

| Kernel | Centers | Radius | Against the entrywise `Ball` operation |
|---|---|---|---|
| `bv_neg_k` | `neg` | $r_x$ | equal: exact |
| `bv_add_k`, `bv_sub_k` | `add_k`, `sub_k` | `bv_add_radius_k(M, rx, ry)`: the radius lines of `ball_add_k` with $M = \max_i\lvert c_{z,i,0}\rvert$ | **equal** to the largest of the $N$ radii of `ball_add_k` |
| `bv_scale_k`, by a `T` | `scale_k` | `bv_scale_radius_k(M, rx, a)`: the radius lines of `ball_scale_k` | **equal** to the largest of the $N$ radii |
| `bv_mul_pow2_k` | `mul_pow2_k` (as built, `bv_mul_pow2_step_k`: the step of `mul_pow2_map_k` and the mask `ec`) | [exact scaling](#scaling-a-ball-by-a-power-of-two), with `ec` over all entries | equal: $c\,r_x$ when every entry is exact |
| `bv_axpy_k` (**not generated**: below) | `axpy_k` | `bv_add_radius_k(M, bv_scale_radius_k(M', rx, a), ry)` | at least the largest; equal when one entry has both maxima |
| `bv_conv_k`, the product of polynomials | `conv_k` | `conv_radius`, [below](#the-product-of-polynomials) | not compared |
| `bv_make_k`, the constructor (added) | the centers given, guarded for one limb (`bv_center_entry_1`, `bv_center_2`) | the radius given (`bv_make_radius`), tested by `bv_make_finish` | not compared |

`bv_norm_upper_k` returns a number and not a `BallVector`; it is after the table.

*As built (2026-11-21).* Each row but `bv_axpy_k` is a loop of `gen/kernels`, `bv_NAME_1` and
`bv_NAME_2`, whose state is that of the fold of maxima of the centers written (`norm_step_k`,
`norm_combine`) and whose finish is `norm_finish_1` on the radius; the radius kernels are
`bv_add_radius_k`, `bv_scale_radius_k`, `bv_neg_radius` (a copy of $r_x$), `bv_mul_pow2_radius`
and `conv_radius`. The scaling by a power of two carries, besides, a mask of exactness and-ed over
the entries (its step `bv_mul_pow2_step_k` returns the center and the mask `ec`), and its radius is
$c\,r_x$ when the mask is true and $c\,r_x$ is zero or above $N$, otherwise the second number after
$\mathrm{RN}(c\,r_x)$; the claim is exactness when every entry and the radius meet the conditions
of `ball_mul_pow2_k`. **`bv_axpy_k` is not a kernel**: the header of `BallVector` is to compose
`bv_scale_k(X, a)` and `bv_add_k` of what it wrote and $Y$, in place, and what is claimed is the
two kernels' claims, composed ([axpy of ball vectors](../architecture.md#axpy-of-ball-vectors)).
The one-pass kernel would need a second fold of maxima in the state, of the scaled centers, which
the generator does not have; `bv_proposals.py` runs it from `experiments/milestone2/kernels/` and
finds its results bit for bit those of the composition. The end of every ball-vector loop, the
radius and the finish, is a function of its own that is never inlined
([Inlining and compile time](#inlining-and-compile-time)).

**Claimed less than this page asks** (2026-11-21), *the last column.* The equalities of the column
(the one radius is the largest of the $N$ entrywise radii, for the sums, the differences, the
scalings, and for the scaling by a power of two when not every entry is exact) are what the
listings compute and what the tests find, not claims: what is claimed of the one radius is
containment (V2), when it is finite (V4), and for `bv_mul_pow2_k` its exactness. No claim of
the vocabulary names another kernel's computation.

**Why the first rows are equalities.** The radius of `ball_add_k` is
$\mathrm{RN}(\mathrm{RN}(a_z E + \mathrm{RN}(r_x + r_y))\,G + H)$ with $a_z$ the magnitude of the
leading limb of the center. Every operation in it is a rounding of a nondecreasing function of
$a_z$, so the formula does not decrease when $a_z$ grows, and evaluating it once at the largest
$a_z$ gives the largest of the $N$ values. The fold on the centers carries that maximum in its
state; the radius is three operations at the end. No a priori bound is used and nothing is lost
in tightness. *Proof:* `ball_add_k_correct` at each entry, and the monotonicity of rounding
(`round_le`). For `bv_axpy_k` the two maxima, of the scaled centers and of the results, may be
attained at different entries, which is the only loss. *Checked:* `batch.py`, 1 500 vectors per
format: equality for the sum and the scaling in every case, and for `axpy` in 76 to 87% of them.

**`bv_norm_upper_k`** returns a number of `T` that is at least $\max_i\lvert c_i\rvert$. For one
limb it is that maximum. For two limbs it is `succ(M)`, with $M$ the largest magnitude of a
leading limb: a normalized pair is strictly between the neighbors of its leading limb
(`normalized_2_between`, `Convert.v`), and a step is monotone. It is at most one step above the
smallest such number of `T`. One step for the whole vector replaces one `abs_upper` per entry.
A norm with weights is the program's own loop, on `abs_upper` and `rmul`
([Building blocks](#building-blocks-on-t)).

*As built (2026-11-21): `bv_norm_upper_k` is not a kernel.* The bound of the centers described
here is `norm_upper_k`, a fold of maxima with the flag, generated and proved (`upper` over `max`,
steps 0 and 1; `FoldNorm.v`, `IeeeFoldNorm.v`); its flag is false for finite centers only when a
leading limb of two limbs is $\pm\Omega$, whose step up is $+\infty$. What a `BallVector` needs is
a bound of every *member*, and the header is to write it as two calls,
$b = $ `add_up_1(norm_upper_k(c), r)`, or $+\infty$ when the flag is false: every member $x$ of
entry $i$ has $\lvert x\rvert \le \lvert c_i\rvert + r \le b$. That inequality is the header's
argument from the two claims, tested in exact arithmetic
(`test_bv.Interp.test_the_norm_of_a_ball_vector`), not the claim of one kernel.

### The product of polynomials

The coefficients of a product of polynomials are sums of products of coefficients, so the radius
has two parts: what the radii of the operands become, and the rounding of the centers. With
$m = \min(n_a, n_b)$ the largest number of terms of a coefficient, $M_a$ and $M_b$ the largest
magnitudes of the leading limbs of the centers, and $(g, t)$ = `bound_dot_k(m)`:

$$r_z \ \ge\ m\,\bigl((1+u)M_a\,r_y + (1+u)M_b\,r_x + r_x r_y\bigr)
\ +\ g\,m\,(1+u)^2 M_a M_b + t .$$

```
conv_radius(ma, mb, rx, ry, m, g, t) -> rz           all nonnegative, m >= 1, g <= 1
  p  = prod(rx, ry)
  q  = fma(mb, rx, p)
  w  = fma(ma, ry, q)
  ab = prod(ma, mb)
  e  = fma(ab, g, w)
  s  = fma(m, e, t)
  hm = prod(m, const up(4*(1+u)^8*eta+eta/(2*u)))
  rz = fma(s, const up((1+u)^7), hm)
```

*Statement:* $r_z$ is at least the right side of the displayed inequality, and `bv_conv_k`
satisfies V1 to V4 with it. *Why it is a radius:* for members $x$, $y$ of the operands,
coefficient $j$ of the exact product differs from the exact product of the centers by at most
$\sum_i(\lvert c_{a,i}\rvert r_y + \lvert c_{b,j-i}\rvert r_x + r_x r_y)$, at most $m$ terms,
and the computed center differs from the exact product of the centers by at most
$g\sum_i\lvert c_{a,i}\,c_{b,j-i}\rvert + t$ by the statement of `dot`.

**The a priori bound and what it costs.** The sums over the terms of a coefficient are replaced
by $m$ times the largest term: $m\,M_a$ for $\sum\lvert c_{a,i}\rvert$ and $m\,M_a M_b$ for
$\sum\lvert c_{a,i}\,c_{b,j-i}\rvert$. For coefficients of comparable size, such as those of a
polynomial in the Bernstein basis, that is the right order. For coefficients that decay it
overestimates by up to the factor $m$; the sum of the magnitudes, one more pass, would remove
most of it and is left out of this milestone. The radius is not obtained by following what $m$
ball products and $m - 1$ ball sums would return: that evaluation inflates at every step, and
this one once.

*Proof:* the statement of `dot`; the chain of roundings of nonnegative values of `radius_4`
(`Ball2.v`), one link longer, whence $(1+u)^7$; the constant of `hm` covers the $\tfrac12\eta$
that each of five roundings can lose, multiplied by $m$, and holds the $N$ that keeps a radius
normal. *Checked:* `batch.py`: `conv_radius` is at least its right side on every case, and
4 500 products of polynomials of up to four coefficients, at four to six bits, are contained,
the needed radius reaching 0.39 of the computed one (`results/batch.txt`; the first version of
this sentence said 0.45). *Smallest precision:* 4 for two limbs.
*Risk: medium.*

*As built (2026-11-21).* `conv_radius` is this listing, proved (`BvConv.v`) from precision 2,
with the requirements that every input is nonnegative, $m$ a count and $g \le 1$ (`at_most`),
which `bound_dot_k` gives when its mask is true. Its claim is of finite results, by the
ruling of 2026-11-21: a result that is not finite is $+\infty$ or a NaN (an FMA of $0$ and
$+\infty$), and the finish turns it into the whole space; the statement above, read for every
result, would be false for the NaN. `bv_conv_1` and `bv_conv_2` are products of two BallVectors,
a loop of a kind of its own: the convolution `conv_k` of the centers, its mask included, the
largest magnitudes $M_a$, $M_b$ of the leading limbs of the operands' centers (one fold of maxima
per operand), the count $m = \min(n_a, n_b)$ as a number of `T` rounded up, one call of
`bound_dot_k(m)`, `conv_radius`, and the finish `bv_conv_finish`, `norm_finish_1` under the `and`
of the convolution's mask and the bound's. The sequential order only; from precision 4 for both.

*V4, fixed by the proof* (the claim `encloses_coefficients`): if both operands are finite ball
vectors and, with $n = \min(n_a, n_b)$,

- $n\,(\mathrm{unit}(K) + \tfrac{\eta}{2u}) \le \tfrac1{16}$ for `bv_conv_2`, and
  $n\,(\mathrm{unit}(K) + \eta) \le \tfrac1{16}$ for `bv_conv_1`, $K$ the kernel of the products
  (`count_when`);
- $r_x r_y \le 2^{e_{\max}-2}$ (`radii_when`);
- every entry $a_i$ has $(\lvert a_i\rvert + r_x)\,r_y \le 2^{e_{\max}-2}$, every entry $b_k$ has
  $(\lvert b_k\rvert + r_y)\,r_x \le 2^{e_{\max}-2}$, and every pair has
  $n\,(\lvert a_i\rvert + r_x)(\lvert b_k\rvert + r_y) \le 2^{e_{\max}-2}$ (`finite_when`),

then the product is a finite ball vector. The condition of the pairs bounds every value that
`conv_radius` and the dot products compute, at most $(1+u)^{14}(1+2u)(1-u)^{-2}\,n\,A\,B$ with $A$
and $B$ the largest $\lvert a_i\rvert + r_x$ and $\lvert b_k\rvert + r_y$, which is below
$0.75 \cdot 2^{e_{\max}}$ from $p = 4$: hence the smallest precision 4. The conditions of each array
alone are what an empty operand needs ($n = 0$, and `conv_radius` computes $M_b r_a + r_x r_y$
before multiplying by $m$), and that of the radii the case of two empty operands. The condition
on the count makes the bound of `dot` given in every format from $p = 4$, and makes the count a
number of the format. It has two forms because the first, with $\eta$ for both, was proved false
for two limbs: $n\,(4u^2 + \eta) \le \tfrac1{16}$ admits counts above the largest number in formats
of a small exponent range ($p \ge 8$ and $e_{\max} \le 2p - 7$), whose count rounded up is
$+\infty$ and whose product is then the whole space; with the smallest normal number,
$n\,\tfrac{\eta}{2u} \le \tfrac1{16}$ bounds $n$ by $2^{e_{\max}-6}$. In `binary64` and
`binary32` the two forms admit the same counts. For one limb the term $\tfrac{u}{1+u}$ already
bounds $n$ by about $2^{p-4}$, and $\eta$ is kept ([Ball vectors](../architecture.md#ball-vectors)).

*Not claimed:* a tight radius for polynomials whose coefficients differ much in size; a
`BallVector` with one radius per entry or with weights, which is not this type.

## Constants at compile time

`rational(num, den)` turns a fraction of two integers into a k-number, with a bound of the error
it made and a flag that says whether it made none. It works in constant expressions and at run
time, and gives the same result in both, because it uses no floating-point operation at all.
Until Kairn has a division, it is also how a program divides by an integer: `rational(1, s)`.

```cpp
template <class X> struct Constant { X value; typename traits<X>::limb_type error; bool exact; };
template <class X> constexpr Constant<X> rational(long long num, long long den) noexcept;
template <class X> constexpr Constant<X> integer(long long n) noexcept;     // rational(n, 1)
template <class X> constexpr bool is_rational_result(const Constant<X>& c, long long num, long long den) noexcept;
```

**Arguments.** Any two 64-bit signed integers, $-2^{63}$ included, with $den \ne 0$. In
particular every `rational(1, s)` with $s$ up to $2^{53}$ and beyond. Then $q = num/den$ is zero
or between $2^{-63}$ and $2^{63}$ in magnitude, so for `float` and `double` the value never
overflows and its first limb is never subnormal; the second limb of a `float` pair can be.

**Statement**, for `X` of limb type `T` and $k$ limbs:

- $k = 1$: `value` $= \mathrm{RN}(q)$.
- $k = 2$: `value` is the normalized pair whose value is
  $\mathrm{RN}(q) + \mathrm{RN}(q - \mathrm{RN}(q))$. There is exactly one: the leading limb of
  a normalized pair is the rounding of its value ([Numbers](phase0/numbers.md#a-k-number)).
- `error` is the smallest number of `T` that is at least $\lvert\mathrm{value} - q\rvert$.
- `exact` is true exactly when $\mathrm{value} = q$, that is when `error` is zero.
- Consequently $\lvert\mathrm{value} - q\rvert \le \tfrac{u}{1+u}\lvert q\rvert$ for one limb and
  $\le u^2\lvert q\rvert$ for two. No underflow term is needed with these arguments: where the
  second limb of a `float` pair is subnormal its error is at most $\tfrac12\eta = 2^{-150}$,
  and $u^2\lvert q\rvert$ is at least $2^{-111}$.
- $den = 0$: in a constant expression the call does not compile; at run time the result is the
  canonical NaN with `error` $= +\infty$ and `exact` false. A value beyond the range of `T`
  cannot occur with these argument types; a later wider argument type returns the canonical
  infinity with `error` $= +\infty$.

$\mathrm{RN}$ is the rounding of the format, ties to even, with gradual underflow.

**Why the second limb is not simply "the rounding of what is left".** The pair
$(\mathrm{RN}(q),\ \mathrm{RN}(q - \mathrm{RN}(q)))$ is not always normalized. When $q$ is very
close to the midpoint of two numbers of `T`, the remainder rounds to exactly half the gap, and
if the first limb is the neighbor with the odd significand the sum of the two limbs rounds to
the *other* neighbor. This happens with 64-bit operands: for a midpoint $A/2^j$ there are
denominators below $2^{63}$ with $num \cdot 2^j - A \cdot den = \pm 1$. In `rational.py`, 733 of
the 40 030 two-limb results in `binary64` (10 000 of them built that way) needed the pair
renormalized. The value does not change; its leading limb is then not $\mathrm{RN}(q)$.

**The computation.** `rational` is written, in `include/kairn/rational.hpp`, and this is what
it does. Integer operations only, and every integer in one 64-bit word: no `__int128`, and no
wider integer.

- Each limb is one division with remainder, of $\lvert num\rvert$ by $\lvert den\rvert$ aligned
  so that the quotient has $p$ bits (fewer in the subnormal range). The integer part is one
  division of words; the rest of the quotient is computed one bit at a time, so that the
  remainder stays below the divisor, hence at most $2^{63}$. Twice the remainder compared with
  the divisor decides the rounding, ties to even.
- For two limbs, what is left after the first limb, $q - \mathrm{RN}(q)$, is that remainder
  over the divisor times a power of two, and the same division gives its rounding.
- The pair is renormalized without forming the sum of the limbs. With $a = \mathrm{RN}(q)$ and
  $b = \mathrm{RN}(q - a)$, the pair $(a, b)$ fails to be normalized exactly when
  $\lvert b\rvert$ is half the gap of $a$ and the significand of $a$ is odd, which is the case
  of the paragraph above; the result is then $(a + 2b,\ -b)$. It is the same value, and the one
  normalized pair of the statement.
- `error` is the remainder of the last division, rounded up in the same way.
- The limbs and the error are assembled from sign, significand and exponent by `std::bit_cast`,
  so that not even the final step is a floating-point operation, and the result cannot depend
  on a rounding mode or on `-frounding-math`.

`X` is `Expansion<T, 1>`, `Expansion<T, 2>`, or `float` or `double` themselves. With these
arguments a second limb that is zero means that the value is exact: what is left after the
first limb, when it is not zero, is at least $\eta$ in magnitude.

The first version of this page described another computation: the dividend of the second
division, and the exact sum of the two limbs, as integers of up to three words, the sum rounded
once more to renormalize. Its widest integer is below $2^{180}$ for two `double` limbs (168 bits
were observed, 110 for `float`). That method gives the same results, and `rational.py` is a
model of it; it is not what ships. Keeping the remainder below the divisor, and recognizing the
one case that needs renormalization, is what brought every integer into one word.

**The check.** `kairn::is_rational_result(c, num, den)` decides whether a result is exactly what
the statement says, by other means than the computation: multiplications by
$\lvert den\rvert$ and by powers of two, additions and comparisons of integers, and no
division. Every number involved is an integer times a power of two, and each residual is scaled
to an integer of three 64-bit words; for a correct result these have fewer than 118 bits, and a
result whose integers do not fit fails the check. With $d = \lvert den\rvert$ it checks

- that each limb is the rounding the statement names: the residual is below half the gap of the
  limb on its side, or equal to it with an even significand;
- for two limbs, that the pair is normalized and is $(a, b)$ or $(a + 2b, -b)$;
- that $\lvert\mathrm{value}\cdot d - num\rvert \le \mathrm{error}\cdot d$, and that the number
  of `T` before `error` fails this, so that `error` is the smallest bound and not only a bound;
- that `exact` is true exactly when that residual is zero.

It runs in every constant evaluation by default (`KAIRN_RATIONAL_CHECK`), where a result that
fails makes the constant not compile, and at run time in a build with `KAIRN_CHECKS`. Its cost
was measured, as [question 5](#open-questions) asked: a fraction of a millisecond per constant
at compile time, and less than a tenth of a microsecond per call at run time;
[the reference page of `rational`](../../reference/rational.md#the-check) has the tables.

**What is machine-checked, and what is tested.** This is integer code written by hand in the
header, not a floating-point kernel, and the generator has no integer IR: there is no generated
model of it and no Rocq theorem about the C++. What can be said honestly:

- *Not machine-checked.* That the C++ returns the specified value for all $2^{128}$ pairs of
  arguments. This holds of the computation and of the check alike.
- *Tested, and for equality.* The specification fixes every bit of the result, so the oracle,
  which computes with exact rationals and shares no code with the header, compares the limbs,
  the error and the flag for equality, not against a bound: every pair of small terms, random
  64-bit terms, powers of two, the extremes, a zero denominator, exact values, fractions built
  next to a tie of the first rounding and of the second, and values whose second limb is
  subnormal. A result one unit off anywhere is a failure. The strata, the nine faults that the
  oracle's own tests plant and require to be caught, and the guards that require each class of
  case to have been met in a run, are in `oracle/README.md`, "rational".
- *Checked in every constant evaluation,* by `is_rational_result`. A constant that compiles has
  been checked against the whole statement, by code that shares with the computation only the
  description of the format, and that divides nothing. Both are written by hand and neither is
  proved; a wrong constant would need the two to be wrong on the same fraction in the same way.
  This is more than question 5 proposed, which was a check of the error bound only.
- *The experiment of this page,* `rational.py`, is not a test of the header. It compares a
  Python model of the three-word method with the specification: 80 060 results per limb type
  and 44 790 in three toy formats, all equal. It showed that the statement can be met with
  integers, and found that the naive pair is not always normalized.
- *Could be machine-checked later:* a Rocq function over the integers that mirrors the
  algorithm, proved against the specification with Flocq; the link from that function to the
  C++ would still be by reading.

*Recorded as:* [deviation 22](phase0/decisions.md#deviations-from-the-brief-flagged), next to
deviation 17 ("shipped code is generated, and every bound is machine-checked"), and a line at
the top of the reference page of `rational`: "specified exactly; tested for equality with an
independent oracle; not machine-checked". *Risk: low to medium* (edge cases of integer code).

## Limbs of another type

**State on 2026-11-23: in Milestone 4.** The owner decided on that date that Milestone 3 is the
CUDA backend for the kernels that are proved, without these conversions, and that they come with
the numbers of three and four limbs: two `float` limbs hold fewer bits than one `double`
([the log](phase0/decisions.md#decisions-log)). Where this page says below that they moved to
Milestone 3, read Milestone 4.

**State on 2026-11-20: moved to Milestone 3.** Nothing of this section is implemented in
Milestone 2, and no kernel of it is generated. The decision that adopted it allowed the move
([question 11](#open-questions): "moved to the next milestone if it does not fit"), and this
page put it first among the things to give up ([Order of implementation](#order-of-implementation)).
The reasons, as they stand at the end of the milestone's generator work:

- It needs a format on every value of the IR, a real model with two roundings, and an oracle
  and an interpreter that carry two formats: the largest change of the generator that is left,
  in the part of Kairn that everything else trusts.
- What it serves is a pass on a device, in `float`, of data built in `double` on the host, and
  the device code is Milestone 3's.
- Nothing that ends Milestone 2 uses it: the first client's ball path has `double` limbs
  throughout.

`lower_as<U>` and `upper_as<U>` for a limb type `U` other than the enclosure's
([question 16](#open-questions)) move with it. The design below is unchanged and is where
Milestone 3 starts.

A program that builds its data in `double` on the host and computes in `float` on a device
needs to move numbers and balls from one limb type to the other without losing the enclosure.
Going from `float` limbs to `double` limbs loses nothing. Going the other way rounds, and the
radius of a ball grows by a bound of that rounding, so that the narrow ball contains the wide
one.

Write $N$ for the narrow format and $W$ for the wide one; $u$ and $\eta$ are those of $N$,
$u_w$ is that of $W$. Every number of $N$ is a number of $W$.

| Conversion | How | Statement |
|---|---|---|
| wide, one limb, to narrow, two limbs | $f_0 = \mathrm{RN}_N(x)$; $r = x - f_0$, exact in $W$; $f_1 = \mathrm{RN}_N(r)$; `fast_two_sum` in $N$ | $z$ normalized; $\lvert x - z\rvert \le u^2\lvert x\rvert + \tfrac12\eta$ |
| wide, two limbs, to narrow, two limbs | $f_0 = \mathrm{RN}_N(x_0)$; $r = \mathrm{RN}_W((x_0 - f_0) + x_1)$; $f_1 = \mathrm{RN}_N(r)$; `fast_two_sum` in $N$ | $z$ normalized; $\lvert x - z\rvert \le \dfrac{(u + u_w)^2}{1 - u_w}\lvert x\rvert + (1 + u_w)\tfrac12\eta$ |
| wide to narrow, one limb | $\mathrm{RN}_N(x_0)$, then as `to_nearest` | the bound of one rounding, plus $u_w\lvert x\rvert$ for two wide limbs |
| narrow, two limbs, to wide, two limbs | `fast_two_sum` in $W$ of the two limbs | exact; normalized in $W$ |
| narrow, two limbs, to wide, one limb | one addition in $W$ | $\mathrm{RN}_W(x)$ |
| a ball, wide to narrow | the center as above; the radius rounded up to $N$, then grown by the bound of the center's conversion in its computed-value form, as a `Ball` radius of the second design | the narrow ball is canonical and contains the wide one |

A value beyond the range of $N$ gives the canonical infinity, and the ball the whole line, by a
fix-up as in the full kernels of Milestone 1: the steps above return a NaN there
($\infty - \infty$), and the result is $(\pm\infty, 0)$ with the sign of $x_0$ whenever $f_0$
or the renormalized first limb is not finite. That includes the case where $f_0$ is the largest
number of $N$ and the renormalization carries beyond it. For `double` to `float`,
$(u + u_w)^2/(1 - u_w)$ is $2^{-48}(1 + 4 \cdot 10^{-9})$.

The factor $1 + u_w$ on the underflow term of the second row is needed in general: when $x_0$
is half the smallest number of $N$, both limbs of the result are zero and the error is all of
$x$, which is $(1 + u_w)$ times $x_0$ at most. With $\tfrac12\eta$ alone the statement holds
when $u_w \le u^2$, as for `double` and `float`, and fails otherwise.

*Checked:* `convert.py`, on five pairs of toy formats, every normalized pair of the wide one or
60 000 of them: the largest error was 0.985 of the bound for one wide limb and 0.982 for two, and
every ball was contained. With $\tfrac12\eta$ alone the second row failed in 1 and 14 cases of
the two pairs of formats with $u_w > u^2$, and in none of the three with $u_w \le u^2$.

*Proof.* $x - \mathrm{RN}_N(x)$ is exact in $W$ because it is a difference of two nearby numbers
of $W$ (Sterbenz), or $x$ itself when the rounding is zero; then one rounding in $W$ and one in
$N$, each with the relative bound of Milestone 1's one-limb kernels, or an absolute
$\tfrac12\eta$ where the rounding in $N$ is in its subnormal range; `fast_two_sum`'s
requirement holds because the second limb is at most half the gap of the first.

*What it needs.* Kernels with two formats, which the IR does not have: two operations,
`narrow a` (a cast, rounded to nearest in $N$) and `widen a` (exact), a format on every value,
and a real model with two roundings and the hypothesis that $N$ is inside $W$. *Risk:*
**medium to high**, all of it in the generator; the statements are low risk. It is the item of
this milestone most easily moved to the next, with the device pass it serves.

## Packed type and containers

`Packed<T, k>` holds $W$ k-numbers, limb $i$ of all of them in one register; `SoA<T, k>` and
its views hold $N$ k-numbers as one array per limb, with element access through a proxy.
Neither has arithmetic of its own. The operations of `Packed` are the packed forms of the
kernels, which the generator already emits and tests lane by lane against the scalar form; the
statement is that of the scalar kernel in each lane. The containers move limbs. What this
milestone states about them is small: an element read from a container is the value written
(limbs are copied, never recomputed); a view does not own or allocate; and the unchecked
constructor from limbs keeps its precondition, a canonical value, which a debug build checks.
The folds above are the loops; the packed type is for the loops a program writes itself.

**As built** (2026-11-21: `kairn/packed.hpp` and `kairn/soa.hpp`). What differs from the
paragraph above, or adds to it:

- **Three forms, chosen by the build:** AVX2 with FMA ($W$ = 4 for `double`, 8 for `float`),
  NEON on AArch64 (2 and 4), and one lane over the scalar kernels everywhere else, so that one
  loop compiles for every target. `KAIRN_PACKED_FORM` says which, and a program may set it; each
  form is in an inline namespace of its own, so that translation units built for different
  instruction sets link into one program.
- **Neither header is included by `kairn/kairn.hpp`:** together they double or triple its cost
  in compile time (0.1 s to 0.2 s with Apple clang, 0.3 s to 1.0 s with GCC 13 and AVX2).
- **`Packed<T, 1>` has no arithmetic.** Rule R3 lets a public header call only entry kernels,
  and the kernels of one limb, `add_1_1` and `mul_1_1`, are not entry kernels: the operators of
  `Expansion<T, 1>` are those of `T`
  ([D6](phase0/decisions.md#d6-one-limb-and-contraction-under-clang)). `Packed<T, 1>` is the
  operand of the mixed operations of two limbs, the result of the conversions, and has the
  exact operations (negation, absolute value, comparisons). Entry forms of the one-limb kernels
  would give it arithmetic; they are not in this milestone.
- **"Limbs are copied, never recomputed" holds of the value, not of the sign of a zero limb.**
  A read of an element of two limbs goes through the guard of `from_limbs` (rule R3, one
  addition of $+0$ per limb), so a limb $-0$ comes back $+0$. An element of one limb is read
  bit for bit.
- **Which reads are checked.** A read from a container or a view uses `from_limbs` in a build
  with checks and the unchecked constructor otherwise. `Packed`'s own `from_limbs_unchecked`
  and `load_unchecked` check nothing in any build, as `Expansion`'s.
- **`SoA` is one allocation,** each limb's array starting at a multiple of 64 bytes; only its
  constructors, its copy and `resize` allocate. Indices are not checked, as with `std::span`.
- **Not provided:** a packed `Ball` or `Interval`, dispatch at run time, any operation across
  lanes, a load that requires alignment.
- **With MSVC the sign of a zero limb is not that of the scalar operation.** MSVC removes, in
  packed code, the addition of $+0$ that guards an operand, so a limb $-0$ stays $-0$; every
  other compiler tested keeps the addition. The values are the same, and the guard still stops
  the contraction it is for (measured under `/fp:contract`). The comparison of `Packed` with the
  scalar operations is bit for bit elsewhere and up to the sign of a zero with MSVC.
- **One lane is written by a blend, not through memory**, in the AVX2 form: MSVC 19.52 at `/O2`
  with `/arch:AVX2` compiles "store the register to an array, assign one element, load the
  array", inlined in a loop over the lanes, to code that loses the assignment (reproduced
  without any Kairn code; `/O1` and `/Od` are right).

## Inlining and compile time

Kairn forces the inlining of every kernel of at most two limbs. That is a choice for speed. A
program in which thousands of ball operations are inlined into a few large functions pays for
it at compile time, and may prefer the kernels as ordinary functions. The rules allow that.

- **No guarantee needs inlining.** Rules R1 to R3 exist to make inlining *safe*: they describe
  what a compiler may fuse once a kernel's body is merged into its caller. A kernel that is
  called through a real call boundary receives its operands as rounded values in registers or
  memory, and a contraction cannot cross the call. The guard of rule R3, which concerns a value
  entering from the program, is then one addition that changes nothing; it must stay, because
  the same header may be inlined in another build, or by link-time optimization.
- **The object-code check already tests the out-of-line form**: it compiles one function per
  kernel and counts its fused instructions ([Testing](../testing.md#object-code)).
- **Where forced inlining matters for speed:** the kernels of one and two limbs called in a
  chain of dependent operations (a call costs more than a two-limb addition), and one limb,
  which must cost what `T` costs.
- **Where it does not:** the fix-up, which on one platform is already a function of its own;
  a batch kernel, which is a loop with the step inlined in it and is itself an ordinary inline
  function, emitted once per translation unit; and any `Ball` or `Interval` operation in code
  that is not on a critical path.
- *As built (2026-11-21), two exceptions to forced inlining that the compilers asked for.*
  `interval_mul_2`, the largest kernel (366 operations after inlining), is an ordinary inline
  function (`ordinary_inline:` in its description), for the compile time of the functions that
  call it. (Corrected on 2026-11-21: this note gave "a function that calls it 1 000 times
  compiled in 1.8 s with GCC 16 against 212 s forced", and no stored measurement has those
  figures: the compile times stored in `results/milestone2/` are those of the three settings of
  `KAIRN_ENCLOSURE_CODE`, on units of balls and on units with intervals of two limbs in which
  the kernel is already an ordinary inline function, none with it forced inline, and 212 s is the
  time of another unit, 10 000 operations of `Ball<double, 2>` inline at `-O3` with GCC 16
  ([Costs, Milestone 2](../results/costs-milestone2.md)). The figures are withdrawn.) And the end
  of every ball-vector loop, its
  radius and its finish, is a function of its own that is never inlined (`KAIRN_GEN_NOINLINE`):
  inline, compilers duplicated it into the paths that leave the loop and folded or hoisted part of
  a copy, so that the fused instructions of the loop were no number of whole copies of its parts,
  which the object-code check refuses ([Ball vectors](../architecture.md#ball-vectors)).

*Proposed:* one macro, set by the program before including Kairn, with three values.
*Inline* (the default): as today. *Outlined:* the kernels of the `Ball`, `Interval` and
`BallVector` operations are plain inline functions that the compiler is asked not to inline;
each is compiled once per translation unit that uses it, and stays usable in constant
expressions. *External:* those kernels are declared only, and one translation unit of the
program defines them, as [Library](phase0/library.md#inlining-and-compile-time) planned for
large numbers of limbs; an external kernel cannot be evaluated at compile time, because a
constant expression needs the body. The three forms compute the same values, since the body is
the same listing. Each is one more configuration for the test tiers and the object-code check.
Compile times of the three, on a unit with many ball operations, are part of the milestone's
report. The names are [question 13](#open-questions).

## IEEE 1788

The text of IEEE Std 1788.1-2017 was read against this page on 2026-11-20; the owner obtained
it. It is not public and is not in the repository, so what follows cites its clauses and does
not quote them. Until then the semantics came from the P1788 drafts and from implementations
([deviation 12](phase0/decisions.md#deviations-from-the-brief-flagged)). This section lists
the points where an implementation of the set-based model can differ, what Kairn does at each,
and what the standard says. Kairn is *modeled on* IEEE 1788.1 and is not a conforming
implementation: the standard requires decorations, text input and output, and operations that
Kairn does not have, and its one interval type has bounds of type `binary64`.

| Point | Kairn | IEEE Std 1788.1-2017 |
|---|---|---|
| The empty set and its bounds | stored $(+\infty, -\infty)$; `lower` and `upper` return these | the same: by convention the lower bound of the empty set is $+\infty$ and the upper $-\infty$ (3.2, Table 4.3), and that pair is its representation (7.1, 7.3) |
| Members | real numbers; $\pm\infty$ can be bounds and are never members | the same (4.2) |
| An operation on an empty operand | empty | the same: the range over an empty box is empty (4.4.4) |
| $[0, 0] \cdot X$ for nonempty $X$, unbounded included | $[0, 0]$ | the same (the example of 4.4.4) |
| The constructor from two numbers, $lo > hi$ | the empty set, silently | the same value (6.7.5); the standard also signals an exception (6.1.4), and its decorated form returns "not an interval" |
| The constructor from two numbers, $[+\infty, +\infty]$ or $[-\infty, -\infty]$, and so from one infinite point | the whole line (decided by the owner on 2026-11-20: an infinity given as a point is what an overflow upstream leaves, and the empty set would discard it) | **differs**: the empty set, as for reversed bounds (6.7.5) |
| The constructor from two numbers, a NaN bound | the whole line, whatever the other bound ([question 1](#open-questions), decided by the owner on 2026-11-20; the [listing](#values-of-an-interval) is `interval_make_1`) | **differs**: the call fails and returns the empty set (6.7.5) |
| The sign of a zero bound | unspecified | **differs**: a zero lower bound is returned as $-0$, every other zero as $+0$ (6.7.6, 7.3) |
| Tightness of $+$, $-$, $\times$ on one limb | tightest for sums and differences; for products tightest outside the range below $2^{2p-1}\eta$, and at most one number wider inside it | **differs** inside that range: the basic operations shall be *tightest* (6.5.2). Kairn's product there is within the standard's second mode, *accurate* (6.5.1): it is inside the tightest result widened by one number on each side |
| Two limbs; `float` bounds | two limbs: bounds within about $8u^2$ and $10u^2$ of the exact ones, plus about twice the smallest normal number; a sum that is exactly zero is returned as zero. `float`: the same statements as for `double` | not types of the standard, whose one type has `binary64` bounds (6.1.1) |
| An overflow on bounded operands | one limb: $[\Omega, +\infty]$; two limbs: the infinite bound on the side of the overflow, or the whole line | one limb: the same, it is the tightest interval of the type; two limbs: valid, not tight |
| `mid` | bounded: within one rounding and $\eta$ of the midpoint, inside the interval; whole line 0; half-line $\pm\Omega$; empty NaN | the special values are the same (6.7.6, 6.1.4). For a bounded interval the standard asks for the midpoint rounded to nearest and for a description of how that case is handled; Kairn's is that number unless a bound is an odd multiple of $\eta$. There the sum of the two halves is within $\eta$ of the exact midpoint *before* the one rounding, so the result is within $\eta$ and one rounding of the midpoint and need not be within $\eta$ of the midpoint rounded to nearest: in every interval of five small formats it was that number or the one next to it (`enclosure_1.py` reports the largest distance, 4 to 16 $\eta$; the first version said four formats) |
| `rad` | the smallest radius for *Kairn's* midpoint; $+\infty$ if unbounded; empty NaN | the same: the smallest number such that the returned midpoint, with it, covers the interval; NaN for the empty set (6.7.6) |
| Hull and intersection | exact; the hull with the empty set is the other operand, the intersection with it is empty | the same (4.5.4, 6.7.4) |
| `equal`, `subset`, `interior`, `disjoint` | on the stored bounds, as [above](#comparisons) | the same on nonempty operands (Table 4.5, with its rule that an infinite bound is strictly inside an equal infinite bound) and on empty ones (Table 4.6): compared entry by entry |
| `less`, `precedes`, `strict_less`, `strict_precedes` | as [above](#comparisons); *as built (2026-11-21):* not kernels of this milestone, until their rows are checked against the test cases below | not in this standard: they are relations of the full IEEE Std 1788-2015, which Annex A lists as not required. Their definitions here are still those of the drafts and of the test cases below |
| `wid`, `mag`, `mig`; cancellative addition and subtraction | not in the interface of this milestone | required (4.5.3, 4.5.6): absent |
| Division, also by an interval containing zero; square root and the rest of the required functions; text | later milestones | required (Table 4.1, 6.8): absent for now. The standard's division by $[0, 0]$ is the empty set |
| Decorations, the "not an interval" value, exceptions | none | required (clause 5, 6.1.4): absent, by the brief |

What the reading changed on this page: the relations of the standard are four, not eight; the
standard has a name, *accurate*, for what Kairn's product is in the underflow range; and its
constructor returns the empty set for a NaN bound, which the owner then chose to depart from,
for the reason of [question 1](#open-questions). Nothing else on the page contradicted the
text.

**What can serve as a check.** ITF1788, the *Interval Test Framework for IEEE 1788*
([ITF1788](phase0/references.md#itf1788)), is a public collection of test cases for the
operations of the standard, written in a small language of its own, for bounds of type
`binary64`. Its framework is under the Apache License 2.0. Its cases carry the license of the
library they came from:

- `libieeep1788_elem.itl`, `libieeep1788_num.itl`, `libieeep1788_bool.itl`,
  `libieeep1788_set.itl` and the other `libieeep1788_*` files (from M. Nehmeier's libieeep1788,
  converted by O. Heimlich) are under the **Apache License 2.0**. They cover the sum and the
  product with empty and unbounded operands, `mid`, `rad`, the comparison relations, the hull
  and the intersection, which is the scope of this milestone. They can be used: converted to
  Kairn's line protocol by a script, stored with their copyright notice and a statement of the
  change, as the license asks, and cited.
- `mpfi.itl`, `fi_lib.itl` and `c-xsc.itl` (from GNU MPFI, FI_LIB and C-XSC) are under the
  **LGPL, version 2.1 or later**. Kairn's rule takes code and data only from MIT, BSD and Apache
  sources, so these are not copied into the repository. A developer may run them from a
  checkout of ITF1788 outside it.

The special values of this page were compared with those files where they are quoted:
`mid` of the empty set, of the whole line and of a half-line; `rad` of the same; the relations
of the empty set and of the whole line with themselves; `mul` of the whole line with $[0, 0]$.
A test case is evidence about the standard, not the standard: the cases were written by people
who took part in its drafting and are used by several implementations. For the four relations
that are not in IEEE Std 1788.1, they are the only check there is until someone reads the text
of the full standard.

*For `Interval<T, 1>` with `T = double`* the cases apply as they are, up to the four rows
marked "differs" above: the constructor with a NaN bound, and with the same infinity twice (the
second decision of 2026-11-20; this sentence first said three rows), the sign of a zero bound,
and a product in the underflow range. For `float` and for two limbs they give the special values
and the conventions, not the bounds.

*State on 2026-11-21:* the cases of ITF1788 are not converted and not in the repository
([question 18](#open-questions)); the comparison with the quoted special values, above, is the
check there is.

## Every new kernel

The names follow Milestone 1: an operation, then the numbers of limbs of its operands; a prefix
for the type it serves; `_full` for a finite core with its fix-up; `_entry` for a building block
that guards its operands. "IEEE" says where the statement lives: *both* (a real-model statement
on finite operands and an IEEE-model one, as for `radd`), *only* (no real-model statement, as
for a full kernel), *core* (a finite core: the real-model statement, and the IEEE-model
statement that a finite result has it). $p$ is the smallest precision the statement is expected
from. `k` stands for 1 and 2.

*As built (2026-11-21).* The table below is the one of the review, corrected to the tree: every
kernel and loop of this milestone in `gen/kernels/` is in it under its real name, with the kind of
its claim (as `gen/claims.json` names it), its smallest precision (`min_precision`) and where its
statement lives; what changed is marked *as built* in its row, and a row marked **not generated**
says why. Every kernel and loop of the table is proved. In the column "IEEE", *real model* says
that a kernel has a real-model statement only, which the IEEE-model proofs of the kernels that
call it use; *spec* that its IEEE-model statement is its claims under the finiteness of each
output's leading limb; *bridge* that a finite leading limb means a finite run, so that the
real-model statement applies.

| Kernel | Inputs, outputs | Requires | Ensures | Rests on | $p \ge$ | IEEE | Risk |
|---|---|---|---|---|---|---|---|
| `next_up`, `next_down` | $a \to r$ | — | `neighbor` up, down ([table](#next_up-and-next_down-on-every-input)) | `Bsucc_correct`, `IeeeOps.v` | 1 | both | low: one operation |
| `two_sum_ord` | $(a, b) \to (s, e)$ | — | `leading_rounded`; `error` with $c = 0$; `normalized` | `fast_two_sum_correct` | 2 | core: finite operands and a finite sum; what it returns otherwise is not expressible as a claim | low: a select in front of a proved kernel |
| `add_down_1`, `add_up_1`, `sub_down_1`, `sub_up_1` | $(a, b) \to r$ | — | `rounded` down, up | `two_sum_ord`; `pred_UP_eq_DN` | 2 | both | low: the argument of `to_down_2` |
| `mul_down_1`, `mul_up_1` | $(a, b) \to r$ | — | `bound` with `steps` 1; `rounded` when `product_large` | `two_prod_exact`; one new lemma (*as built:* `mult_error_format_ge`) | 2 | both | medium: the lemma at the edge of the range |
| `mul_dir_1` | $(a, b) \to (d, v)$ | neither a NaN (`not_nan`) | the same two, and zero for a zero factor (`zero_factor`) | as above | 2 | both | medium |
| `two_sum_entry`, `fast_two_sum_entry`, `radd_entry`, `add_down_entry`, `add_up_entry`, `sub_down_entry`, `sub_up_entry` | as the kernel called | as the kernel called | as the kernel called | `guard_ieee`, `Guard.v` | 2 | as called | low: two guards |
| `interval_make_k` | $(lo, hi) \to (z_\ell, z_u)$ | canonical bounds, for two limbs | `makes_interval`: the whole line for a NaN bound or the same infinity twice, the empty set for reversed bounds, the interval otherwise | the way of `IeeeMake.v` | 1 | only | low |
| `interval_neg_k` | $X \to Z$ | `interval` | `encloses_interval`, exact | — | 1 | only | low |
| `interval_add_1`, `interval_sub_1` | $(X, Y) \to Z$ | `interval` | `encloses_interval`, `tight` rounded, bounded exactly within $\Omega$ | `add_down_1`, `add_up_1` | 2 | only | low |
| `interval_mul_1` | $(X, Y) \to Z$ | `interval` | the same, with `steps` 1 unless `product_large` | `mul_dir_1`; the lemma of the rectangle | 1 (*as built*; first written 2) | only | medium: many cases |
| `add_ball_2_2`, `mul_ball_2_2` | $(x, y) \to (z, d)$ | normalized | `normalized`; `error`; `encloses z d` | `ball_add_2_correct`, `ball_mul_2_correct` | 3, 4 | real model (*as built*; first written core) | low: the ball with radii zero |
| `add_down_2_2`, `add_up_2_2`, `sub_down_2_2`, `sub_up_2_2` | $(x, y) \to l$ | normalized | `normalized`; `outward` with $A$, $B$, and `exact_when` the exact value is zero | the row above; `add_up_1` and `neg` (*as built*, for `sub_down_1`); `two_sum_ord`; for the zero, `add_2_2_correct` and `normalized_2_zero` | 3 | real model (*as built*; first written core) | medium: the first upper bound of a radius |
| `mul_dir_2_2` | $(x, y) \to (l, h)$ | normalized | `normalized`; `outward`, both sides | the same | 4 | real model (*as built*; first written core) | medium |
| `mul_ext_2_2` | $(x, y) \to (l, h)$ | canonical, not NaN | `bound` in extended real numbers, $0 \cdot \infty = 0$; *as built:* `normalized` and `outward` read in extended real numbers, with `zero_factor` | `mul_dir_2_2`; `IeeeFull.v`'s cases | 4 | only | medium |
| `interval_add_2`, `interval_sub_2` | $(X, Y) \to Z$ | `interval` | `encloses_interval`, `tight` $A$, $B$ and exact for a bound that is zero, bounded within a quarter | the cores; the bridge of `add_2_2` | 3 | only | medium |
| `interval_mul_2` | $(X, Y) \to Z$ | `interval` | the same, and I6 (`zero_factor`) | `mul_ext_2_2`; `lt_2_2_ieee_correct` | 4 | only | **high**: the largest listing and proof |
| `interval_hull_k`, `interval_intersection_k` | $(X, Y) \to Z$ | `interval` | `encloses_interval`, exact; *as built:* `interval_set`, exact | `Compare.v`, `IeeeExt.v` | 1 | only | low |
| `interval_mid_rad_k`, `interval_to_ball_k`, `interval_split_k` | $X \to (m, r)$, a ball, two intervals | `interval` | [stated above](#midpoint-radius-and-the-conversions); *as built:* `ball_of_interval` (`ieee1788` and `ball`; for two limbs with `finite_when`), `splits` | `sub_up_1`; `add_ball_2_2`, `radd`, `to_up_2`, `mul_pow2_2` | 2, 3 | only | low for one limb, medium for two |
| `interval_contains_k`, `interval_subset_k`, `interval_positive_k`, `interval_negative_k`, `interval_zero_k`, `interval_empty_k`, `interval_entire_k` | $\to$ a mask | `interval` | `predicate`, exact; *as built:* `certain`, exact | `Compare.v` | 1 | only | low |
| `interval_less_k`, `interval_less_equal_k`, `interval_equal_k` | $(X, Y) \to$ (yes, no) | `interval` | `trit`, exact | `Compare.v` | 1 | only | low |
| the eight relations of IEEE 1788, `interval_rel_NAME_k`; *as built:* `interval_rel_equal_k`, `interval_rel_interior_k`, `interval_rel_disjoint_k`, with `interval_subset_k` above; the four of the full standard **not generated** ([Comparisons](#comparisons)) | $(X, Y) \to$ a mask | `interval` | `predicate` on the sets; *as built:* `certain`, exact | `Compare.v` | 1 | only | low; the definitions are the risk, not the proofs |
| `ball_to_interval_k`, `ball_lower_k`, `ball_upper_k` (*as built:* `ball_lower_as_k`, `ball_upper_as_k`) | a ball $\to$ bounds | `ball` | `encloses_interval`; `rounded` for one limb; *as built:* `interval_of_ball` (outward for two limbs, with `bounded_when`), `set_bound` (rounded for one limb; for two limbs with `error` of form `A`) | the directed sums | 2, 3 | only | low |
| `ball_from_interval_k` | $(lo, hi) \to$ a ball | — | [stated above](#midpoint-radius-and-the-conversions): the whole line for a NaN bound, for the same infinity twice and for an unbounded interval; the empty set for $lo > hi$; *as built:* `makes_ball` (`midpoint_when` for two limbs; `rel`, `abs`, `smallest_radius` for one) | `two_sum_ord`, `add_up_1`; `interval_to_ball_1` | 2 | only | low |
| `ball_narrow_2_1` (*added*: [above](#midpoint-radius-and-the-conversions)) | a ball of two limbs $\to$ one of one limb | `ball` | `encloses`, B1 to B4, finite within a quarter | `radd` | 2 | only | low |
| `ball_contains_point_k`, `ball_contains_ball_k`, `ball_less_k`, `ball_less_equal_k`, `ball_equal_k`, `ball_positive_k`, `ball_negative_k`, `ball_zero_k` | $\to$ masks | `ball` | `predicate` for the signs; `certain` and `trit`, exact for one limb without overflow; *as built:* `certain` for the signs (exact) and for `contains` (exact for one limb), `trit` for the comparisons (`exact_when` $r_x + r_y \le \Omega$ for one limb) and for `ball_contains_point_2` | `two_sum_ord`, `abs_2`, the comparisons; `add_ball_2_2` | 1 for the signs, 2, 3 | only | medium for two limbs |
| `ball_hull_k`, `ball_intersection_k`, `ball_split_k` | balls $\to$ balls | `ball` | `encloses`, of a union, an intersection, two halves; *as built:* `ball_set`, `ball_splits` | the conversions; `ball_add_k_full` | 2, 3 | only | medium: compositions |
| `ball_mul_pow2_k`, `ball_mul_pow2_k_full` | $(c_x, r_x, c) \to (c_z, r_z)$ | normalized, $r_x \ge 0$, $c$ a positive power of two | `normalized`; `encloses`, with `exact_when` on it: the conditions per limb | `mul_pow2_2_exact`; `up_above` and the smallest gap of the format, for the two steps | 2 | core, only | low |
| `dot_step_k`, `axpy_step_k`, and the folds `sum_k`, `dot_k`, `axpy_k`, `add_k`, `sub_k`, `scale_k`, `mul_pow2_k`, `conv_k`; *as built:* the 30 loops of [the table of the folds](#sum-dot-axpy-convolution) (`mul_pow2_map_k` for `mul_pow2_k`), their steps `sum_entry_step_k`, `sum_fast_entry_step_2`, `add_entry_step_k`, `sub_entry_step_k`, `sub_1_1`, `scale_step_k`, `mul_pow2_step_k`, `axpy_step_1`, `axpy_step_2_1`, `axpy_step_2` and the `axpy_entry_step` of each, and the finishes `fold_finish_k` | arrays $\to$ a number or arrays, and a flag | valid elements | the bound of the fold as a function of $n$; `normalized`; *as built:* `fold_error`, `entries`, `coefficients`, and `finite_or_nan` with the flag | the tree theorem and the theorems of the two orders, which are proved (`Summation.v`, `SummationKernels.v`); the kernels of Milestone 1; the bridge, step by step | 1 for one limb; 3, 4 (2 for the fast sum, the scaling and `mul_pow2_map_2`) | core (*as built:* the steps bridge, the loops in the extended domain) | low for the statements, of which `sum_k` and `dot_k` are proved in the real model; **medium to high** for the fold in the generator |
| `bound_sum_k`, `bound_dot_k` | $m \to (g, ok)$, $(g, t, ok)$ | $m = 0$ or $m \ge 1$; `format(half)` | `upper`: $g \ge \gamma_m$, when `ok`; *as built:* also `holds` $m\varepsilon \le \tfrac12$ when `ok`, and `upper` of $t$ for the dot products | `rnd_lower`; `gamma_le_poly` and `pow_minus_1_le_gamma`, which are proved | 1 for one limb; 3, 4 | real model | low |
| `acc_add_k`, `acc_mul_k`, `acc_merge_k`, `acc_radius_k` | the state of an accumulator | valid | the bound of `dot` for what was added; *as built:* each kernel the claims of the sum it makes and `rounded` of the sum of magnitudes, `acc_radius_k` `upper` and `holds` under its mask; the bound of `dot` is the theorem of [the class](#the-accumulator) | the tree theorem; `chain_step` | 3, 4 (*as built:* 1 for the kernels of one limb but `acc_radius_1`, 2; 3 for the sum and the merge of two limbs, 4 for the product) | core (*as built:* spec) | medium |
| `norm_upper_k`, `bv_norm_upper_k` (*as built:* `bv_norm_upper_k` **not generated**, a composition of `norm_upper_k` and `add_up_1`, [BallVector](#ballvector); with `norm_upper_k`, its kernels `norm_step_k`, `norm_combine`, `norm_finish_k`) | an array $\to r$ | valid | `upper`, at most one step above the smallest; *as built:* `upper` over `max` with `steps` 0 and 1, `maximum` of the steps and the combination, `finite_or_nan` of the finishes | `normalized_2_between` | 1 | core (*as built:* the loop in the extended domain, the kernels real model and `finite_or_nan`) | low |
| `bv_neg_k`, `bv_add_k`, `bv_sub_k`, `bv_scale_k`, `bv_mul_pow2_k`, `bv_axpy_k`, with `bv_add_radius_k`, `bv_scale_radius_k`; *as built:* `bv_axpy_k` **not generated** (a composition of `bv_scale_k` and `bv_add_k` in the header); added: `bv_make_k` with `bv_center_entry_1`, `bv_center_2`, `bv_make_radius`, `bv_make_finish`; `neg_1` and `bv_neg_radius` of the negation; `bv_mul_pow2_step_k` and `bv_mul_pow2_radius` of the scaling by a power of two | ball vectors $\to$ a ball vector and a flag | canonical | V1 to V4; *as built:* `encloses_entries` (with `radii_when`, and `finite_from` 2 for `bv_add_1`, `bv_sub_1`, `bv_scale_1`; exact for `bv_neg_k`, exact under conditions for `bv_mul_pow2_k`), `makes_ball_vector`; the radius kernels `upper` | the `Ball` theorems entry by entry; `round_le` | as `Ball`; *as built:* 1 for `bv_neg_k`, `bv_make_k`, `bv_add_1`, `bv_sub_1`, `bv_scale_1`; 2 for `bv_scale_2`, `bv_mul_pow2_k`; 3 for `bv_add_2`, `bv_sub_2` | only | medium: the fold, and the second pass |
| `bv_conv_k`, with `conv_radius` (*as built:* and `bv_conv_finish`) | two ball vectors $\to$ one | canonical | V1 to V4; *as built:* `encloses_coefficients` with `count_when`; `conv_radius` `upper`, of finite results | the statement of `dot`; `radius_4`'s chain | 4 (`conv_radius` 2) | only | medium |
| `narrow_1_1`, `narrow_1_2`, `narrow_2_2`, `widen_2_1`, `widen_2_2`, `narrow_up`, `ball_narrow_k` (**moved to Milestone 3**) | a number or ball of one limb type $\to$ of the other | normalized; $N$ inside $W$ | [stated above](#limbs-of-another-type) | Sterbenz; the one-limb bounds | 2 | both | medium to high: two formats in the IR |

That is roughly ninety kernels, counting each number of limbs and each direction, of which
roughly thirty have a listing that is not a composition of two others. `rational` is not among
them. *As built (2026-11-21):* 160 kernels and 44 loops over arrays of this milestone, 223
kernels and 44 loops in all; the counts grew with the forms the page did not list (the entry forms
of the folds, the steps of the maps, the kernels of the folds of maxima and of the ball vectors,
the constructor of a `BallVector`) and the kernels of the enclosure interface for two limbs.

## Order of implementation

The first use of this milestone by the first client needs little of it: one `Ball<T, 2>` per
coefficient, which exists, with the public building blocks, `rational`, the exact scaling of a
ball by a power of two, and if possible the enclosure interface. `BallVector` and the batch
kernels serve a second step. The waves are ordered accordingly. Within a wave the lines run in
parallel; the letters are the tracks: **G** generator and claims, **P** proofs, **O** oracle,
**H** public headers, **T** tests, **D** documentation.

**Wave 1: what the first pull request needs.**

1. G: the additions to the claims for one-limb kernels (`rounded` with two operands, `bound`,
   `exact_when`); the rule that makes a kernel with no fused operation but `prod` `constexpr`;
   `_entry` kernels. O: judging those claims, non-finite operands included.
2. G, then P and H in parallel: `two_sum_ord`, the directed sums and products, `next_up`,
   `next_down`, the entry forms; `rmul` and `mul_pow2_2` in constant expressions with the lemma
   of the two products.
3. G, P, H: `ball_mul_pow2_k` and its full form; `ldexp` and `half` on `Ball`.
4. H, O, T, independent of everything else: `rational`, its corpus and the equality test.
   *Done:* the header, its check, and the oracle's test for equality
   ([Constants at compile time](#constants-at-compile-time)).
5. H, P: the part of the interface of `Ball` that needs no interval: `lower_as`, `upper_as`,
   `contains`, the signs, the comparisons, `split`; the list of functions that do not round,
   and the debug build's check taken off them.
6. P, from the first day and depending on nothing: the tree theorem and the lemma on
   $\gamma$. *Done:* they are proved, with the two orders as functions on lists and the bounds
   of the sums and dot products of one and two limbs
   ([Summation over any tree](#summation-over-any-tree)).

**Wave 2: intervals.** Depends on 1.1 and 1.2.

1. `Interval<T, 1>`: G, then P (the rectangle lemma is the long part), O (intervals with
   empty and unbounded operands; the cases converted from ITF1788), H.
2. In parallel with 2.1: the cores of two limbs, `add_ball_2_2` to `mul_dir_2_2`, with the
   `outward` claim and its closed form; P for the real model.
3. After 2.2: `interval_add_2`, `interval_sub_2`, then `mul_ext_2_2` and `interval_mul_2`.
4. After 2.1: the rest of the interface (conversions, hull, intersection, midpoint and radius,
   the relations of 1788), and `ball_from_interval_k`.

**Wave 3: folds.** Depends on wave 1 only, and can start with it; the generator is its critical
path.

1. G: the fold description, its Rocq model over lists in the shape of `fold_seq` and
   `fold_lanes`, the check of the zero state, the scalar loop; arrays in the interpreter and
   the line protocol. O: exact sums and dot products. Then the lane order and the packed loops.
2. P: the statements of `sum_k` and `dot_k` for the generated models, each by an equality of
   steps and a theorem that exists; those of `axpy_k`, `conv_k`; the statements in the IEEE
   model; `bound_sum_k`, `bound_dot_k`. H: the functions on arrays, `traits<X>::sum(n)` and
   `dot(n)`.
3. H, P: the accumulator. H: `Packed`, `SoA` and the views as public types.

**Wave 4: BallVector.** Depends on wave 3 and on 1.3: the kernels, their radii, the flag and
the second pass; `conv_radius`; V1 to V4.

**Wave 5: closing.** The conversions between limb types (G first: two formats) were to be
here; they moved to Milestone 3 on 2026-11-20 ([Limbs of another type](#limbs-of-another-type)). D throughout,
and here the pages that the brief asks of the milestone: the concepts (intervals, balls,
`BallVector`, when to use which), a tutorial per new type, the reference pages. T: the
brute-force tier and the exhaustive tier on the new kernels, the three inlining modes, compile
times, benchmarks; the report.

**What is at risk of not fitting**, in the order I would give them up:

1. The conversions between limb types: they need a second format in the IR and serve a pass on
   a device that is the next milestone's. *Given up on 2026-11-20:* moved to Milestone 3.
2. The lane order of the folds in packed code, if the generator's work on loops runs long: the
   sequential order alone already gives the statements, the bounds and `BallVector`.
3. The proof of `interval_mul_2`. Its containment can be tested exhaustively on small formats
   long before it is proved; until then it carries the `UNVERIFIED` marker, as the brief
   allows, and decision [D8](phase0/decisions.md#d8-workload-priority) puts intervals of two
   limbs after balls.
4. The closed form of the tightness of two limbs (I4), if the first upper bound of a radius
   costs more than expected: containment and I5 do not depend on it.
5. `bv_conv_k`'s V4 and the accumulator's radius, which are the least reused.

**State at the end of the milestone (2026-11-21).** Of the list above only the first was given
up; the other four were done: the lane order in packed code, the proof of `interval_mul_2`, the
closed form of the tightness of two limbs (the claim `outward`), V4 of the product of polynomials
and the accumulator's radius are all proved. Wave by wave, on this tree:

- **Wave 1.** Done: 1.1 and 1.2 (the claims, the rule of the product, the entry forms, the
  directed sums and products and the neighbors, public in `blocks.hpp`); 1.3 (`ball_mul_pow2_k`
  and its full form, `ldexp` and `half` of a `Ball`); 1.4 (`rational`); 1.6 (the tree theorem).
  Of 1.5, the kernels of the interface of `Ball` are generated and proved, and the public
  functions are `lower_as`, `upper_as`, the midpoint and the signs; `contains`, the comparisons
  and `split` of a `Ball` have no public function yet (the state before the public interface was
  completed: see the note after this list). The functions that do not round lost the
  check of the rounding mode, as decided on 2026-11-20.
- **Wave 2.** Done: 2.1 (`Interval<T, 1>`, public; the cases of ITF1788 are not converted,
  [question 18](#open-questions)), 2.2 and 2.3 (the cores of two limbs, the sums, differences and
  products of intervals of two limbs, public). Of 2.4, every kernel is generated and proved
  (the conversions, the hull, the intersection, the midpoint and the radius, the predicates, the
  comparisons, three relations of IEEE 1788 and the subset, `ball_from_interval_k`); public are
  the hull and the intersection, and for one limb the midpoint, the radius, the split and the
  conversions (the state before the public interface was completed: see the note after this
  list). The four relations of the full standard were not made
  ([Comparisons](#comparisons)).
- **Wave 3.** Done: 3.1, the folds in the generator, both orders in scalar code and the lane order
  in packed code, and four more kinds of loop (maps, folds of maxima, convolutions, ball vectors);
  3.2 for the proofs: every statement of the folds, the maps and the convolutions in both models,
  and the bound kernels; the kernels and the theorem of the accumulator (3.3). Not done: the
  public functions on arrays, `traits<X>::sum(n)` and `dot(n)`, the accumulator's class and the
  public `Packed`, `SoA` and views ([Packed type and containers](#packed-type-and-containers);
  `Packed`, `SoA` and the views are public since: see the note after this list).
- **Wave 4.** The kernels of `BallVector` are generated and proved, V1 to V4 with the conditions
  of [BallVector](#ballvector); `bv_axpy_k` and `bv_norm_upper_k` are compositions, not kernels.
  The public `BallVector` is not on this tree.
- **Wave 5.** The conversions between limb types moved to Milestone 3. The inlining modes are
  built (`KAIRN_ENCLOSURE_CODE`, [question 13](#open-questions)), with their compile times in
  [Costs, Milestone 2](../results/costs-milestone2.md); a tutorial on intervals is written
  (`docs/tutorials/intervals.md`), and the reference pages are generated for every kernel. No
  record of a run of the brute-force tier on the kernels of this milestone, no benchmarks and no
  report of the milestone are on this tree.

*State on 2026-11-21, later the same day.* Since the list above was written, on `main`: the
public interface of `Interval` and `Ball` is complete, every function of the table of
[One enclosure interface](#one-enclosure-interface) for one limb and two (`contains`, the
comparisons and `split` of a `Ball`, and the midpoint, the radius, the split and the conversions
of an interval of two limbs, among them); `Packed`, `SoA` and the views are public
([Packed type and containers](#packed-type-and-containers)); two more tutorials are written, on
bisection (`docs/tutorials/bisection.md`) and on a vector loop (`docs/tutorials/vector-loop.md`);
and the first part of the milestone's benchmarks is recorded
([Benchmarks, Milestone 2](../results/bench-milestone2.md)). Still not on `main`: the public
functions on arrays, `traits<X>::sum(n)` and `dot(n)`, the accumulator's class and the public
`BallVector`. Still no record of a run of the brute-force tier on the kernels of this milestone,
and no report of the milestone. (On 2026-11-22 those headers are public: the state of that date at the top of this page.)

*The exhaustive tier on emulated formats (2026-11-22).* The plan lists it in this milestone and
the brief describes it ("the scalar core instantiated on tiny emulated formats"); until the audit
of 2026-11-21 it did not exist: only the interpreter enumerated small formats, and the compiled
C++ was cross-checked in `binary32` and `binary64` alone. As built: the scalar kernels are printed
a second time, by the printer of `scalar.hpp` with the limb type as a parameter (a test shows the
two listings equal token for token outside the literals), for a test-only limb type computed with
integers in a format chosen at run time (`kairn::emulated::Number`, `tests/emulated/`), which
shares no code with the oracle or the interpreter and is validated against both the oracle's
rounding and the machine's `float` and `double`. All 223 kernels and 44 loops of that day (233 and 47
since the entry forms of rule R3 joined: the tier's plan is built from the claims file) run in it, in both
orders and both forms of the fix-up, and the constant-evaluation path of the 160 kernels that have
one. The oracle judges every operand of 77 kernels at precision 8 and of 15 kernels of one limb
at precisions 9 to 11, in the formats `fp:p:(2-2p):1` of the statements, and 500 000 random cases
per stratum, or 20 000 arrays, of every other kernel and loop; and the lines are compared byte for
byte with the interpreter's. One whole run of the plan on the Linux machine: 1 172 199 035 lines,
no failure and no difference. A slice runs in the full tier (270 tests) and a fortieth each night.
Less than the brief asks, in two ways
([deviation 27](phase0/decisions.md#deviations-from-the-brief-flagged)): gradual underflow only,
since nothing in the library states anything about flush-to-zero arithmetic yet, so that variant
goes with those statements (to Milestone 4, since the owner's decision of 2026-11-23 on the scope
of Milestone 3); and kernels of three or more limbs of input are
sampled, not enumerated (at precision 8 their enumerations exceed $4 \cdot 10^{10}$ cases).

## Open questions

Each with the options and what I recommend.

**State on 2026-11-20**, after the review of this page
([decisions log](phase0/decisions.md#decisions-log)):

- The recommendation is adopted for questions 2 to 4 and 6 to 19. For question 6 nothing is
  given up that was promised: [Operations](phase0/operations.md#interval) already claims the
  tightest product of one limb only outside the underflow range.
- Question 2 is settled as (b) and is applied above: the
  [directed sums of two limbs](#bounds-of-two-limbs) have the two lines, their statement has
  the case of a sum that is zero, with its proof, and `directed_2.py`, `interval_2.py` and
  `enclosure_2.py` judge it.
- Questions 1 and 5 were the owner's, since the first departs from IEEE 1788 and the second
  ships a function whose bound is not machine-checked. Both were decided on 2026-11-20 as
  recommended. Question 1, (b): a NaN bound gives the whole line, for `Interval(lo, hi)` and
  for the ball from an interval. It is applied above, in the listings and statements of
  [`interval_make_1`](#values-of-an-interval) and
  [`ball_from_interval_2`](#midpoint-radius-and-the-conversions), which `interval_1.py` and
  `enclosure_1.py` judge, and it is recorded as
  [deviation 23](phase0/decisions.md#deviations-from-the-brief-flagged). Question 5, (b):
  `rational` is specified exactly, tested for equality with the oracle, checked in every
  constant evaluation, and recorded as
  [deviation 22](phase0/decisions.md#deviations-from-the-brief-flagged). It is written since,
  and [its section](#constants-at-compile-time) describes what the header does: the
  computation is not the one this page first gave, and the check is of the whole statement.
- The summation theorems are proved since ([Summation over any tree](#summation-over-any-tree)).
  The proof changed two statements of this page, which are revised above: what is required of
  the zero state of a fold, and the bound of the dot product of one limb.

**State at the end of the milestone, 2026-11-21.** Every question is answered as recommended or
decided, and what was decided is built, with these remarks: 3 is (a), the infinite bound on the
side of an overflow; 4 is (a), `bound_sum_k` and `bound_dot_k`, proved; 6, 7, 8, 9, 10, 14 and 15
are (a), as the kernels show; 11 and 16 moved to Milestone 3; 12 is left for later; 13 was decided
on 2026-11-20, below; 17 is the first form, the lemma being proved at the boundary; 18 and 19 are
(a) and not carried out yet, below.

1. **A NaN bound given to the constructor of an interval.** *Decided by the owner on
   2026-11-20: the whole line*, for `Interval(lo, hi)` and for the ball from an interval alike,
   whatever the other bound is; $lo > hi$ stays the empty set, and so did $[+\infty, +\infty]$
   and $[-\infty, -\infty]$ until the owner, later the same day, made them the whole line too
   ([values of an interval](#values-of-an-interval)). A NaN usually means that something upstream failed, and the empty set is the
   one value that a verified computation must never produce by accident: an empty box is
   discarded, and a root with it. The standard signals an exception there, which Kairn cannot.
   Milestone 1 already made a `Ball` with a NaN *center* the whole line. The option not taken
   was the empty set, as IEEE 1788 returns and as this page was first written. The cost was five
   operations in each of the two listings (two tests of a NaN, a mask, two selects); with the
   second decision it is one comparison and two selects. Both are deviations from the standard,
   which are recorded.
2. **The sum of exact zeros in two limbs.** *Settled on 2026-11-20: exact.* The directed sums
   have two more lines after `add_ball_2_2`, `zd = eq(z0, 0); dd = select(zd, 0, d)`, and `dd`
   in place of `d`. It is sound because the bound of `add_2_2` is relative: a computed sum of
   zero means that the exact sum is zero ([the proof](#bounds-of-two-limbs)). So a sum that is
   exactly zero is returned as zero, as for one limb, and `certainly_zero` can be true of a
   computed interval. The option not taken was the listing as first decided, without the two
   lines, where $[0, 0] + [0, 0]$ was $[-H, H]$. The products are not concerned: they have the
   rule of the zero operand, and the same two lines would be wrong for them.
3. **An overflow in a two-limb interval kernel.** (a) The infinite bound on that side, hence
   the whole line when both overflow. (b) Keep a finite bound of the right sign,
   $2^{e_{\max}-2}$, which the proved conditions of Milestone 1 justify; it needs a constant of
   the top of the range in the IR. *Recommended: (a) now*; (b) if a use for the sign at
   overflow appears.
4. **The exported bound as a function of $n$.** (a) A generated kernel in `T` arithmetic, as
   above: proved, valid up to about $n\varepsilon \le \tfrac14$, and above $\gamma$ by the
   factor $(1 + 2x)(1 - x)$ with $x = n\varepsilon$: a few $u$ when $x$ is small, an eighth at
   $x = \tfrac14$. (b) The
   exact $\gamma_{n-1}(\varepsilon)$ rounded up, computed with the integers of `rational`:
   the smallest number of `T`, valid for all $n\varepsilon < 1$, tested for equality, not
   machine-checked. *Recommended: (a)*: a bound that a program builds its own proof on should
   be on the proved side.
5. **How `rational` is recorded.** *Decided by the owner on 2026-11-20: a deviation, a test
   for equality, and a check run in every constant evaluation*
   ([deviation 22](phase0/decisions.md#deviations-from-the-brief-flagged)). The option not
   taken was the deviation and the test alone. The condition of the recommendation, that the
   check cost little at compile time, was measured and holds, and the check that was written
   covers the whole statement and not only the error bound
   ([Constants at compile time](#constants-at-compile-time)).
6. **Products below $2^{2p-1}\eta$.** (a) One number wider, as decided. (b) Rescale the
   operands by a power of two when the product is in that range, as `kv` does, and get the
   exact rounding everywhere; four to six more operations and two selects, and a proof by
   cases. *Recommended: (a)*; the range is below $10^{-291}$ for `double`.
7. **An empty state for `BallVector`.** (a) None: two states, as the first client has.
   (b) One, a NaN radius, as for `Ball`. *Recommended: (a)*: every batch kernel would carry a
   third state for a set that no operation of this milestone produces.
8. **Exact predicates for `Ball<T, 2>`.** (a) Certain, as above. (b) Exact, with the sign of a
   sum of five limbs by an exact expansion of fixed length. *Recommended: (a)*; (b) belongs
   with the arithmetic of four limbs.
9. **Predicates on the empty set.** (a) False and *unknown*, as above. (b) Vacuous truth, as
   the relations of the standard. *Recommended: (a)* for `certainly_*` and the three-valued
   comparisons, (b) only for the functions named after the standard's.
10. **The midpoint of a half-line.** (a) $\pm\Omega$, as the standard. (b) Something else in
    the interval. *Recommended: (a)*.
11. **The conversions between limb types.** (a) Generated, with two formats in the IR.
    (b) Written by hand in the header, argued and tested, as `ldexp`'s steps. *Recommended:
    (a)*, moved to the next milestone if it does not fit. *Moved to Milestone 3 on
    2026-11-20*, with (a) kept as the way to do it.
12. **An accumulator of unnormalized limbs.** Not stated. Options: leave it to a later
    milestone; or state the bound of cascaded summation as a target now and prove it with
    three and four limbs. *Recommended: later*, with a benchmark first of what it would save.
13. **The inlining macro**: its name and its three values, and whether "outlined" should be
    the default for `Interval<T, 2>`, whose product is several hundred operations.
    *Recommended:* the default stays "inline" for everything of at most two limbs but
    `interval_mul_2` and the folds, which are plain inline functions from the start. *Decided on
    2026-11-20* ([decisions log](phase0/decisions.md#decisions-log)): `KAIRN_ENCLOSURE_CODE`,
    with the values `KAIRN_ENCLOSURE_CODE_INLINE` (the default), `_OUTLINED` and `_EXTERNAL`, for
    the operations of `Ball` that round; negation and the constructors stay inline.
    `interval_mul_2` is an ordinary inline function, as recommended, and the end of a ball-vector
    loop is never inlined ([Inlining and compile time](#inlining-and-compile-time)).
14. **The entry forms.** (a) Seven guarded kernels, as above. (b) Document a precondition
    ("do not pass a product"). *Recommended: (a)*: rule R3 exists because (b) fails silently.
15. **The steps of `interval_mul_1`.** (a) Eight, as decided. (b) Choose the least and the
    greatest of the four pairs $(p, e)$ by the comparison of pairs, then one step each; the
    undecided case below $2^{2p-1}\eta$ has to be carried in the pair. *Recommended: (a) now*,
    (b) as an optimization with its own proof once a benchmark shows the steps dominate.
16. **`lower_as<U>` for a limb type `U` other than the enclosure's.** It needs the conversions
    of question 11; until then only `U = T`. With them it is Milestone 3's.
17. **The band test of the directed product**: `lt(ap, P)` with the new lemma, or `le(ap, P)`
    with Flocq's lemma only and a statement that excludes $\lvert ab\rvert = P$.
    *Recommended:* the first; the second is the fallback. *Built as the first* (2026-11-20): the
    lemma holds from a rounded product of $(1 - u)P$ on ([Rounding a product down and
    up](#rounding-a-product-down-and-up)).
18. **The cases of ITF1788.** (a) Convert the Apache-licensed files and keep them in
    `tests/`, with their notices. (b) Do not store them; run them from a checkout.
    *Recommended: (a)*, for those files only. *State on 2026-11-21:* adopted and not carried out;
    no case of ITF1788 is in the repository, and the four relations that only the full standard
    has wait for them ([Comparisons](#comparisons)).
19. **The guard on arrays of `T`.** A sum of one-limb numbers over an array the program filled
    is one addition per element, and the guard of rule R3 doubles it. (a) Guard, as for two
    limbs: the exported bound then holds of the values in the array whatever the compiler
    does. (b) Treat one limb as [D6](phase0/decisions.md#d6-one-limb-and-contraction-under-clang)
    does, like `T`: no guard, and a statement that allows a product of the program to be fused
    into the sum. *Recommended: (a)*, measured before it is final: in packed code the guard is
    one more addition per register, and a bound that a compiler setting can falsify is not one.
    *State on 2026-11-21:* (a) is built: the loops over supplied arrays that add their elements
    are folds of their own, `sum_1_entry` and the others named `_entry`, whose steps guard
    ([Folds](#folds-the-extension-of-the-ir)). No public function calls them yet, and no
    measurement of the guard's cost is recorded on this tree. *Since (2026-11-22):* the functions of
    `kairn/batch.hpp` call them; the cost of the guards is in the row of 2026-11-21 of
    [the decisions log](phase0/decisions.md#decisions-log) on the strict rule.

## Experiments

Everything is in
[`experiments/milestone2/`](https://github.com/danielepanozzo/kairn/tree/main/experiments/milestone2):
the proposed kernels as descriptions in the generator's format (`kernels/`), evaluated by the
generator's exact interpreter, and one script per group of statements, which judges them with
exact rationals. The recorded output of each script is in `results/`.

| Script | Judges | On |
|---|---|---|
| `directed_1.py` | the directed sums and products of one limb; `two_sum` in place of `two_sum_ord` | every pair of values of nine formats, 2 to 5 bits |
| `interval_1.py` | I1 to I5 for `Interval<T, 1>`; its constructor, with the whole line for a NaN bound | every pair of intervals of two formats; samples of three; every pair of values for the constructor |
| `directed_2.py` | the bounds of two limbs: normalization, side, both forms of the tightness; `Fast2Sum` without ordering | 2.0 million cases, 3 to 6 bits |
| `interval_2.py` | I1 to I5 for `Interval<T, 2>`; a zero bound of the exact range of a sum is returned as zero | 12 000 to 39 000 pairs per operation and format |
| `enclosure_1.py`, `enclosure_2.py` | midpoint and radius, the conversions (a zero bound of a ball of two limbs included), `split`, the ball from an interval with its three kinds of result, the exact and the certain predicates | every value of four or five formats; samples for two limbs |
| `scaling.py` | the exact scaling of a ball; `next_up` and `next_down` on every value; the two executions of a product | every case of four formats |
| `batch.py` | the tree theorem, `dot` of two limbs, the fused `dot` of one limb in the two orders, the bound kernels, the radii of `BallVector`, the product of polynomials | random cases at 4 to 6 bits; counts up to $2^{52}$ in `binary64` |
| `rational.py` | an integer algorithm for `rational`, the three-word method of this page's first version, against the specification; not the header, which the oracle tests | 80 060 results per limb type; three toy formats |
| `convert.py` | the conversions between a wide and a narrow format | five pairs of toy formats |
| `constants.py` | $A$ and $B$ in `binary64` and `binary32` | exact |
| `rules_report.py` | the generator's own rules on the 33 descriptions | no refusal but the absence of claims |
| `predicates_2.py` (*added*) | the predicates and comparisons of a ball of `gen/kernels`: for two limbs every answer given is right, and the band of the answers not given; for one limb, exact unless both sums overflow | 20 000 cases at three to five bits; every pair of balls of three formats |
| `ballvector.py` (*added*) | the constructor of a `BallVector`, `bv_make_k` | every list of up to three centers of a toy format and every radius, infinities and NaN included; random lists in `binary64` and `binary32` |
| `accumulator.py` (*added*) | the kernels of the accumulator: the inequality on the magnitudes, the claim of the radius, the chain with `bound_dot_k`, the mask | random histories at 4 to 6 bits; `binary64`, `binary32` |
| `bv_proposals.py` (*added*) | `bv_mul_pow2_k`, generated, and the proposed `bv_axpy_k` against the composition `bv_add_k(bv_scale_k(X, a), Y)` | 1 500 cases per toy format, 400 in `binary64` and `binary32` |
| `bv_conv.py` (*added*) | `bv_conv_k`: V1 to V3, the flag, containment coefficient by coefficient | 1 500 products per toy format, 400 in `binary64` and `binary32` |

The 33 descriptions pass single assignment, R1, R2, R3, the non-finite cone and the checks of
kinds and constants as the generator has them today; they carry no claims, since the claims
need the vocabulary this page adds. No statement of this page, as it stands, fails in any run.

*State on 2026-11-21.* The descriptions proposed in `kernels/` moved to `gen/kernels/`, with their
claims, as each was generated, and the scripts run them from there (`common.py` takes a kernel
from `gen/kernels/` when it has one); `kernels/` keeps the one proposal that is not generated,
`bv_axpy_2.fold` with its kernels. `rules_report.py` now reports 55 descriptions, 4 in `kernels/`
and 51 in `gen/kernels/`: no refusal, and 8 remarks that a description of `kernels/` has no claim.
The recorded outputs are of the descriptions as generated; `scaling.py` is among them, and runs
the two generated scalings of a ball (the paragraph below first said it had moved to the
generator). Every statement held in every run.
Three were *changed* by a run before they were written here: the renormalization of the
two-limb bounds, the second limb of `rational`, and the conversion to a narrow format at the
top of its range.

Two more were false as first written and no run had caught them, because the cases lay outside
what the scripts ran. A separate reading of the mathematics of this page, made without the
scripts' conclusions, found them: the underflow term of the conversion of two wide limbs, which
was $\tfrac12\eta$ and holds only when $u_w \le u^2$; and the comparisons of balls of one limb
that are not strict, which were wrong when both sides overflow. Both are corrected above, and
`convert.py` and `enclosure_1.py` now run the cases that show them. The lesson for the
milestone is the one of Milestone 1: a statement is tested on formats chosen to break it, by
someone who did not write it, before anyone tries to prove it.

**Since the first version of this page.** The two decisions of 2026-11-20 changed four
listings: `interval_make_1` and `ball_from_interval_2` (a NaN bound), `add_down_2_2` and
`add_up_2_2` (a sum that is zero). The rule against subnormal constants changed two:
`ball_from_interval_2` again, and the scaling of a ball. The scripts that judge them were
rerun, and the recorded outputs are those of the listings as they stand, with one exception:
`scaling.py` and the two descriptions of the scaling are with the generator, where they are
rerun. (*2026-11-21:* the two descriptions are in `gen/kernels/`; `scaling.py` stayed here, runs
them, and its output is recorded in `results/scaling.txt`.) The proof of the summation theorems added one case to `batch.py`, which no run had
covered: the fused dot product of one limb, in the two orders.
