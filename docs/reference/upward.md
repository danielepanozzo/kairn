# The round-up interval: its kernels

The kernels of the round-up interval are the family of the opt-in header `kairn/upward.hpp`, which
`kairn/kairn.hpp` does not include and which requires the rounding mode upward, set by
`kairn::upward::Scope`, and the options of [The round-up interval](../concepts/upward.md) (GCC and
Clang `-frounding-math`, MSVC `/fp:strict`). Each kernel has a page of its own, written by
`docs/tools/reference.py` from `gen/claims.json` like every other
([The round-up interval](index.md#the-round-up-interval) in the index lists them, with the status
of each). This page says what those pages mean where they differ from the pages of the default
interval kernels: how a state is stored, what their statements are about, in which model, and what
is assumed outside the proofs. The design is the
[design page of the round-up interval](../developer/design/upward.md).

## The stored pair

A state of the round-up interval is two numbers of `T`, the two lanes of one register: lane 0, first
in memory, the upper bound $u$, and lane 1 the lower bound negated, $n$. The interval $[a, b]$ is
the pair $(u, n) = (b, -a)$:

| State | $(u, n)$ | Members |
|---|---|---|
| the empty set | $(\mathrm{NaN}, \mathrm{NaN})$ | none |
| a nonempty interval $[a, b]$ | $(b, -a)$: neither lane a NaN, both in $(-\infty, +\infty]$, and $-n \le u$ | the real numbers $x$ with $a \le x \le b$ |
| among them the whole line | $(+\infty, +\infty)$ | every real number |
| $[a, +\infty]$, $a$ finite | $(+\infty, -a)$ | $x \ge a$ |
| $[-\infty, b]$, $b$ finite | $(b, +\infty)$ | $x \le b$ |

These are the *canonical* states. As for the default interval, the members are real numbers:
$[1, +\infty]$ does not contain $+\infty$. No lane of a canonical state is $-\infty$, and a NaN lane
is never alone; a pair with one NaN lane, a lane $-\infty$ or crossed lanes ($-n > u$) is not a
state, and nothing is stated about it ([States](../developer/design/upward.md#states)).

On a kernel's page a state is named by its pair: $X = [-x_n, x_u]$, stored as $(x_u, x_n)$, is the
input `x` of the description, whose lanes are the inputs `xu` and `xn`; the output $Z$ is
$(z_u, z_n)$. So a lower bound always appears negated, $-x_n$, and a result's lower bound is
$-z_n$.

The section "C++" of a kernel's page lists the operations of `kairn/upward.hpp` that reach it, in
namespace `kairn::upward`: `upward::Interval<T>` there is `kairn::upward::Interval<T>`,
`upward::View<T>` and `upward::View<const T>` the views of two arrays that the functions on arrays
write and read, and `Interval<T, 1>` the default interval. An operation that rounds says so: it runs
only inside an upward scope, and a function on arrays holds its own
([The round-up interval](../concepts/upward.md)).

## What the statements say

The statements are those of the default interval kernels of the same name, read on the state the
pair stands for (the requirement that an operand is a canonical state, I1 to I5 of the arithmetic,
the hull, the intersection, the constructor, the predicates and the comparisons). What differs:

- **Both lanes round upward.** I4 of a sum, a difference or a product says that the lower bound is
  the lower bound of the exact range rounded down, $-z_n = \mathrm{RD}(\ell)$, and the upper bound
  its upper bound rounded up, $z_u = \mathrm{RU}(h)$. Since $\mathrm{RD}(t) = -\mathrm{RU}(-t)$,
  that is $z_n = \mathrm{RU}(-\ell)$: both lanes are rounded in the direction that widens the
  interval, under the one mode.
- **The products are exactly rounded.** The I4 of the product, and of the product by a number, has
  no step of slack, where the default one-limb product may be one number of `T` wider when a
  product of bounds is nonzero and below $2^{2p-1}\eta$
  ([Differences from the default interval](../developer/design/upward.md#differences-from-the-default-interval)).
- **Operations with a number.** The sum and the product with a number $t$ of `T` range over the
  members of `Interval(t)`, written $\langle t\rangle$: $\{t\}$ for a finite $t$, every real number
  for an infinite $t$ or a NaN, as the default type makes `Interval(t)`. A number is never empty,
  and is a bounded operand of I5 when it is finite.
- **The conversions** to and from an interval of the default type state the same set: the result
  is canonical, empty exactly when the operand is, and has the same members, so the same bounds; the
  empty set is $(\mathrm{NaN}, \mathrm{NaN})$ here and $(+\infty, -\infty)$ in the default type.
- **The sign of a zero bound** is not claimed, as for every kernel: here it is unspecified, and it
  can differ from the default type's and between x86-64 and arm64.

The claims that say this are those of
[Claims of the round-up interval](../developer/architecture.md#claims-of-the-round-up-interval):
the requirement `upward(U, N)`, sets and outputs named by their stored pair `{"upper", "nlower"}`,
`numbers` and the kind `same_set`; every entry of the family carries `"rounding": "upward"`.

## The model

Every statement of the family is in the IEEE model only (Flocq's model of IEEE 754, with signed
zeros, infinities, NaN and overflow): a kernel of the family has no statement in the model of real
numbers. The generator prints each kernel as a function of Flocq's binary floating-point numbers
into `proofs/gen/UpwardModel.v` and its statement, `K_spec`, into `proofs/gen/UpwardStatements.v`,
in the vocabulary of `proofs/theories/IeeeUpwardVocabulary.v`; `proofs/gen/UpwardAudit.v` prints the
axioms of the theorem of every statement that the claims mark proved. A listing uses four operations
of its own ([The operations of the IR](../developer/design/upward.md#the-operations-of-the-ir)):

| Operation | Meaning | In the model |
|---|---|---|
| `add_ru a b` | IEEE 754's sum rounded upward, toward $+\infty$ | `Bplus` with `mode_UP` |
| `mul_ru a b` | IEEE 754's product rounded upward | `Bmult` with `mode_UP` |
| `unord a b` | whether $a$ or $b$ is a NaN | a test of each |
| `max_nl a b` | the greater of $a$ and $b$, and $b$ when $a$ is a NaN | any function with the property `max_nl_ok` |

The maximum is a property, not one function, because the two instructions that compute it in one
step, x86's `MAXPD` and arm64's `FMAXNM`, differ in the sign of a zero: a statement that uses it
holds for every maximum with the property, and both instructions have it
([The maximum](../developer/design/upward.md#the-maximum)). No operation of a listing rounds to
nearest. A line of two statements separated by ` | ` is a *pair line*: the two lanes of one
instruction, lane 0 on the left; the model, the statements and the claims read it as its two
statements ([The pair form](../developer/design/upward.md#the-pair-form)).

The kernel's page gives the status of its statement, from `gen/claims.json`, and names its theorem
and the audit file that prints the theorem's axioms when it is proved; the
[index](index.md#the-round-up-interval) marks every kernel that is not.

## What is assumed outside the proofs

A proof is about the model. That the compiled code computes what the model says is assumed: each
`add_ru` and `mul_ru` of a generated kernel runs as IEEE 754's operation rounded upward in the
format of `T`, on the values the listing names, and each `max_nl` as one of the two instructions on
quiet NaNs. That holds where the thread's rounding mode is upward with flush to zero and
denormals-are-zero off, which the header's scopes make so, and where the compiler emits the
operations as written inside the scope, which the options and the header's barriers make so (on
MSVC a barrier per scope, with a weaker assurance). It is the program's to arrange, as
[The round-up interval](../concepts/upward.md#what-the-program-guarantees) says, and
[What is not machine-checked](../concepts/correctness.md#what-is-not-machine-checked) lists it. The
kernels that do not round (the negation, the hull, the intersection, the constructor, the
conversions, the predicates and the comparisons) give the same result in every rounding mode; they
still assume no flush to zero, under which a comparison reads a subnormal number as zero.

## Two limbs

The round-up interval of two limbs, `kairn::upward::Interval<double, 2>` of `kairn/upward2.hpp`
([Two limbs](../concepts/upward.md#two-limbs)), has 21 kernels, `upward_*_2`, with claims of their
own, `gen/claims_upward2.json`, from which `docs/tools/reference.py` prints their pages as it prints
the others ([The round-up interval of two limbs](index.md#the-round-up-interval-of-two-limbs) in the
index lists them). Their statements are in the IEEE model only, in
`proofs/gen/Upward2Statements.v`, and `proofs/gen/Upward2Audit.v` prints the axioms of the theorem
of each that is proved; the plan and its decisions are on the design page,
[Two and four limbs rounded upward](../developer/design/upward-multi.md). What differs from one limb:

- **The state.** The interval $[a, b]$ is two *upper pairs*: $(u_h, u_l)$ of value $b$ and
  $(n_h, n_l)$ of value $-a$, each the exact sum of its two limbs, and each *upper-normalized*,
  $h = \mathrm{RU}(h + l)$, so that $h$ alone is the tightest `double` above the bound. The canonical
  states: the empty set, both heads NaNs and each second limb a NaN or a zero; a nonempty interval,
  each pair upper-normalized with finite limbs, or $(+\infty, 0)$ for an unbounded side, a head
  $\pm\Omega$ with a second limb zero, and $a \le b$. A page names a state by its limbs:
  $X = [-(x_{nh} + x_{nl}), x_{uh} + x_{ul}]$.
- **The bounds are not exactly rounded.** I1 to I3 of the arithmetic are those of one limb. In place
  of I4, a bound: for bounded operands whose exact range has its bounds within $2^{e_{\max}-1}$ in
  magnitude, half the overflow threshold, the result is bounded and each of its bounds is outside
  the exact one $v$ by at most $A\,\lvert v\rvert + B$, with $A = 64u^2$ and $B = 16\eta$ for the sums
  and $A = 40u^2$ and $B = 8\eta$ for the products. In place of I5, one direction: a bounded result
  has every member of the range within $\Omega$. The slow path of the products,
  `upward_mul_special_2`, claims no distance at all; the negation is exact; the conversion to one
  limb and the bounds `lower()` and `upper()` are the bounds rounded outward; the predicates are
  exact; the conversions from one limb and to the default type have the same members. The width and
  the radius are rounded up, at least the exact one, and within $A\,W + B$ of it, rounded up, for a
  width $W$ within $2^{e_{\max}-1}$.
- **The minimum precision** is 6 bits for the sums, the width and the radius and 7 for the products,
  where it is 1 for every kernel of one limb: the statements are proved from those precisions on.
  `double` has 53.
- **What the statements assume of the operations.** The listings use, besides `add_ru`, `mul_ru`,
  `unord` and `max_nl`, the operations `sub_ru`, `fma_ru` and `fms_ru` of IEEE 754 rounded upward
  and four that are taken as variables with a property, as `max_nl` is: the minimum `min_nl`, the
  tests of the sign `le0` and `lt0`, and the test of equality `same`
  ([The operations of the IR](../developer/design/upward-multi.md#the-operations-of-the-ir)). Each
  machine form of each has the property. Two statements assume one property more of an operation,
  which their descriptions' `assumes:` lines name and their pages print: the square, that the
  maximum of two NaNs is a NaN, and the product of the functions on arrays, that `same(a, a)` is true
  for every `a` that is not a NaN. Every machine form has both, so they narrow the functions the
  statements cover, not the code.
- **Where the algorithms come from.** Each claim cites the function of the experimental header of
  version 0.5.0 that its algorithm comes from; that header, unverified, is no longer in the library,
  and the kernels are what the generator prints from their descriptions.

What is assumed outside the proofs is what it is for one limb ([above](#what-is-assumed-outside-the-proofs)),
for the operations of two limbs: each operation that rounds upward runs as IEEE 754's in the scope,
`upward_to_interval_2`'s sums run rounded to nearest outside it, and each `min_nl`, `max_nl`, `le0`,
`lt0` and `same` runs as one of its machine forms.

## Four limbs

The round-up interval of four limbs, `kairn::upward::Interval<double, 4>` of `kairn/upward4.hpp`
([Four limbs](../concepts/upward.md#four-limbs)), has 21 kernels, `upward_*_4`, with claims of their
own, `gen/claims_upward4.json`, from which `docs/tools/reference.py` prints their pages as it prints
those of two limbs ([The round-up interval of four limbs](index.md#the-round-up-interval-of-four-limbs)
in the index lists them). Their statements are in the IEEE model only, in
`proofs/gen/Upward4Statements.v`, and `proofs/gen/Upward4Audit.v` prints the axioms of the theorem
of each; all 21 are proved. The plan and its decisions are on the design page,
[Four limbs rounded upward, proved for every number of limbs](../developer/design/upward-k.md). What
differs from two limbs:

- **The state.** The interval $[a, b]$ is two *upper expansions*: $(u_0, u_1, u_2, u_3)$ of value
  $b$ and $(n_0, n_1, n_2, n_3)$ of value $-a$, each the exact sum of its four limbs, each limb and
  the next an upper-normalized pair, $z_i = \mathrm{RU}(z_i + z_{i+1})$, so that the head alone is
  the tightest `double` above the bound. The canonical states: the empty set, both heads NaNs and
  each later limb a NaN or a zero; a nonempty interval, each expansion an upper expansion with finite
  limbs, or $(+\infty, 0, 0, 0)$ for an unbounded side, a head $\pm\Omega$ with every later limb
  zero, and $a \le b$. A page names a state by its limbs:
  $X = [-(x_{n0} + x_{n1} + x_{n2} + x_{n3}), x_{u0} + x_{u1} + x_{u2} + x_{u3}]$.
- **Soundness only.** The claims are the design page's stage 1
  ([Claims](../developer/design/upward-k.md#claims)). The sums, the products, the square and the
  slow path of the products claim I1 to I3 and, in place of I5, that a bounded result has every
  member of the range within $\Omega$; they claim no I4, no distance from a bound of the result to
  the exact one. The width and the radius are at least the exact ones, $+\infty$ for an unbounded
  interval and a NaN for the empty set, with no bound from above. For the sum, a bound of that
  distance is proved in the real model for every number of limbs from three
  (`proofs/theories/UpwardKRealSumExcess.v`), but it is not carried to these statements, so no page
  claims it. The other kernels claim what their two-limb counterparts claim: the negation is exact,
  the conversions to one and to two limbs and the bounds `lower()` and `upper()` are the bounds
  rounded outward, the predicates are exact, the conversions from one and from two limbs have the
  same members, and the conversion from the default type, `from_interval<4>`, has each bound outside
  the exact one $v$ by at most $16u^4\,\lvert v\rvert$ for a range within $2^{e_{\max}-1}$.
  `to_interval` has no kernel of its own: it is the conversion to two limbs, then
  `upward_to_interval_2`.
- **The minimum precision** is 4 bits for `upward_mul_4` and `upward_sqr_4`, which run the same
  network, and 1 for every other kernel: the statements are proved from those precisions on.
  `double` has 53. At precision 1 the two statements are false; at precisions 2 and 3 they are not
  proved, and no violation was found in 16,382,044 cases measured there
  ([The minimum precision of the products](../developer/design/upward-k.md#the-minimum-precision-of-the-products)).
- **What the statements assume of the operations.** The listings use the operations of two limbs but
  `lt0` and `same`: of those taken as variables with a property, only `max_nl`, `min_nl` and `le0`.
  No description has an `assumes:` line.
- **Where the algorithms come from.** The networks are written once for every number of limbs in
  `gen/kairn_gen/upward_k.py`, which traces them at $k = 4$ into the descriptions, and each claim
  cites the network it runs ([The networks](../developer/design/upward-k.md#the-networks),
  [The other kernels](../developer/design/upward-k.md#the-other-kernels)). The conversion from the
  default type cites the experimental, unverified header of versions 0.5.0 and 0.6.0;
  `kairn/upward4.hpp` replaced it in version 0.7.0.

What is assumed outside the proofs is what it is for two limbs, for the operations of four limbs:
each operation that rounds upward runs as IEEE 754's in the scope, `to_interval`'s second step,
`upward_to_interval_2`, runs rounded to nearest outside it, and each `min_nl`, `max_nl` and `le0`
runs as one of its machine forms.

## Any number of limbs

`kairn::upward::Interval<T, K>` of `kairn/upward_k.hpp`, for `float` and `double` and every $K$ from 2 to
`KAIRN_UPWARD_MAX_LIMBS` (16 by default) ([Any number of limbs](../concepts/upward.md#any-number-of-limbs)),
is the type of two limbs at $K = 2$ and that of four at $K = 4$, with their kernels; every other $K$
runs the 7 generic kernels, `upward_*_k`, of the template `include/kairn/gen/upward_generic.hpp`.
Their pages are printed from their own claims, `gen/claims_upward_k.json`
([The round-up interval of any number of limbs](index.md#the-round-up-interval-of-any-number-of-limbs)
in the index lists them). What differs from four limbs:

- **One statement for every number of limbs.** Each statement, in `proofs/gen/UpwardKStatements.v`,
  quantifies over $k$ and over two lists of length $k$ for each operand: it is the four-limb
  statement of the same operation with the lengths of the result added. The sums, the difference,
  the negation and the sum with a number hold for every $k \ge 2$ at every precision; the
  products, the square and the product by a number for every $k \ge 3$ with
  $4(k-1)^2 \le 2^p$, up to $k = 2049$ for `float` and $k = 47\,453\,133$ for `double`. The type
  refuses at compile time a $K$ that a statement does not cover. `proofs/gen/UpwardKAudit.v`
  prints the axioms of each theorem and applies it at binary64 and binary32; all 7 are proved
  ([Every number of limbs](../developer/design/upward-k.md#every-number-of-limbs) on the design page).
- **Soundness only.** As at four limbs, the statements claim I1 to I3 and, in place of I5, that a
  bounded result has every member of the range within $\Omega$; no statement says how far a bound of
  a result is from the exact one, and no width is claimed. The negation is exact.
- **The slow path of the products**, `mul_special_k`, has no statement of its own: it is proved as
  part of each product that calls it, and has no page.
- **One description.** The model the statements are about (`proofs/gen/UpwardKModel.v`) and the C++
  of the template are printed from one description, `gen/kairn_gen/upward_generic.desc`, whose text
  each page shows for its kernel in place of a listing; what that adds to what is trusted is on the
  design page ([What is new to trust](../developer/design/upward-k.md#what-is-new-to-trust)).
- **The rest of the type** calls no generic kernel: the bounds, the predicates and the constructors
  from numbers are the kernels of one limb on the heads, the conversions from and to the default
  type those of four and two limbs, and the conversions between numbers of limbs moves of limbs,
  argued and not machine-checked; the index lists each with what it calls.

What is assumed outside the proofs is what it is for four limbs, for the generic kernels.
