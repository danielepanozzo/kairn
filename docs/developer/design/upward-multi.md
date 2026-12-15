# Two and four limbs rounded upward: design of the proofs

`kairn::experimental::upward2::Interval` (two limbs, `include/kairn/experimental/upward2.hpp`) and
`kairn::experimental::upward4::Interval` (four limbs, `upward4.hpp`) are opt-in intervals of
`double` computed under the rounding mode upward, shipped without proofs by the exception the
[experimental](../../concepts/experimental.md) page describes. This page is the plan for proving
them: what a state is, the operations the kernel IR must gain, the kernels and their listings, the
statements, the replacement of the four-limb integer cold path, how each family is to be proved
and in which model, how the generated code is to reach the hand-written header's speed, where the
proved types live, and the order of the work. It follows [The round-up interval:
design](upward.md) (the one-limb type, proved), whose rules, pair form, barriers, scopes and
environment carry over unless this page says otherwise; notation is that of
[Numbers](phase0/numbers.md): $p$ the precision, $u = 2^{-p}$, $\eta$ the smallest positive
subnormal number, $\Omega$ the greatest finite number, $\mathrm{RU}$ rounding toward $+\infty$.

**State on 2026-12-09.** When this page was written nothing it proposes was implemented. What
existed: the two experimental headers and their checks; the proof probes of the two-limb sum and
product (`experiments/upward2/proofs/`, Rocq 9.0.1 and Flocq 4.2.2, real model, no overflow,
audited, not built by the CI); the measurements of the two experiment READMEs; and, for this page,
a throwaway measurement of fallbacks for the four-limb type
([The four-limb fallback](#the-four-limb-fallback)), whose source is kept in
`experiments/upward4-fallback/`. Steps M1 to M8 have since been done
([Work breakdown](#work-breakdown)): the operations, the real-model proofs in the library, the
bridge, the generator's part (the IR operations, the rules, the interpreter, the 21 listings and
the generated model and statements), the products' slow path replaced by the one-limb product
(decision 9), the C++ printers and their header `include/kairn/gen/upward2.hpp`
([Measured](#measured-step-m5)), and the theorems of all 21 kernels in the IEEE model on all
values: the sum family, the constructor, the conversions, the bounds, the predicates, and the five
products (`upward_mul_2`, `upward_mul_special_2`, `upward_mul_num_2`, `upward_sqr_2` and the
arrays' `upward_mul_sel2_2`) ([Where the proofs are now](#what-exists)). The statements of the
square and of the arrays' product each assume one property more of an operation (decisions 10 and
11). The arrays' product had a fault in its listing near $\Omega$, which its statement exposed
([open question 7](#open-questions), settled): its listing now also tests its candidates' heads,
and an element that fails the test takes the proved scalar product (decision 12, step M7d). Step
M8 has put the generated header behind the library's `<kairn/upward2.hpp>`,
`kairn::upward::Interval<double, 2>`, and removed the experimental two-limb header
([As built](#as-built-step-m8)); the experimental four-limb header stays. *(Since, version 0.7.0,
2026-12-10: the four-limb type `kairn::upward::Interval<double, 4>` is built by
[the generic plan](upward-k.md) and its 21 kernels are proved (stage 1: soundness, no width claim);
the experimental four-limb header and its arrays header are removed, decision 19. No experimental
header is left.)* *(Since, version 0.9.0, 2026-12-11: `kairn/experimental/` holds a header again,
`expansion4.hpp`, the experimental number of four limbs under rounding to nearest (partly verified: its sum and difference proved),
`kairn::Expansion<T, 4>`, the first step of Milestone 4: not an interval and not of this page
([Experimental headers](../../concepts/experimental.md)).)*

**Four limbs: replaced.** The four-limb parts of this page (the sections titled "Four limbs", the
four-limb fallback, step Q0 and the outline Q1 to Q4) are the plan as it stood before decision 14:
four limbs are now to be proved by theorems written for every number of limbs and instantiated at
four, as [Four limbs rounded upward, for every number of limbs](upward-k.md) designs. Those parts are
kept as the record of what was measured and decided then; where they differ, the new page holds.

**What is decided, and by whom.** The owner's decisions of 2026-12-08, 2026-12-09 and 2026-12-10 are
what [Decisions](#decisions) lists (16 to 19 are about four limbs, on the questions of
[the four-limb page](upward-k.md#open-questions); 20 to 24 were taken during the four-limb work).
Everything else on this page is a proposal, marked *(proposed)* where
it is made and listed in [Proposals](#proposals) for review.

## In short

- **Two limbs first, in full.** Every public operation of `upward2.hpp` and its functions on arrays
  becomes a kernel of the IR (21 kernels), each with a statement in the IEEE model: the result is
  canonical, empty exactly when an operand is, contains the exact range, and is within a proved
  width bound of it: $64u^2|v| + 16\eta$ for a sum, $40u^2|v| + 8\eta$ for a product, $v$ the
  bound of the exact range (the constants of the probes). The header's algorithms do not change,
  but for the products' slow path, which becomes the proved one-limb product on the first limbs and
  claims no width bound (decision 9): the products reach it only outside the hypothesis of their
  own bound (argued from precision 4 on and tested; proved from precision 7, the statements'
  minimum, for the product, the square and the product by a number in step M7).
- **Seven operations and a constant join the IR**: `sub_ru`, `fma_ru`, `fms_ru` (Flocq's `Bminus`
  and `Bfma` with `mode_UP`, checked in Flocq 4.2.2's source: `Bminus_correct`, `Bfma_correct`),
  `min_nl` (no minimum exists in Flocq: specified by a property, as `max_nl` is), the tests `le0`,
  `lt0` and `same` (the header's tests of bits on arm64, specified by properties) and the constant
  `max` ($\Omega$) ([The operations of the IR](#the-operations-of-the-ir)).
- **The forms.** The product's listing is the form `table` (one candidate per lane, its operands
  chosen by selects), and the type's form `branch` is a way of *printing* it: a case split that
  leaves out of each path the operations it does not use, as the scalar printer already does for its
  fix-ups. `sel2` is the arrays' listing; `eight`, the slow path, is replaced by the one-limb
  product (decision 9); `sel4` and the sums `lean` and `sloppy` are dropped.
- **Four limbs: soundness first.** No test of exactness in the four-limb header is needed for
  soundness: every fast path is an upper bound for all inputs, and only the invariant (the
  canonical form) and the special values need a test. So the integer cold path is replaced by
  *(proposed)* "keep the fast result where its invariant holds; otherwise renormalize once; otherwise
  normalize the result to two limbs; for special values and overflow, the proved two-limb kernel on
  the truncated operands", lane by lane. Measured on the 20 classes of the checks: every result
  contained the exact range and was canonical; the widths are the header's on 14 classes and close to
  them on the others, except the deep cancellations (within $9.2\,u^4$ of the operands instead of
  the result), the products whose results fall below $2^{-860}$, and the width of intervals narrower
  than about $2^{-150}$ of their bounds.
- **Two models, one bridge.** The probes are in the real model with no overflow. A new bridge for
  programs rounded upward, `IeeeBridgeUp.v`, carries a real-model theorem to the IEEE model where no
  value of the real run reaches $2^{e_{\max}}$; the overflow and special cases are separate,
  short, IEEE-model arguments, through the listings' selects ([The two models](#the-two-models)).
- **The interface.** `kairn::upward::Interval<double, 2>` and `<double, 4>`, in `<kairn/upward2.hpp>`
  and `<kairn/upward4.hpp>`, beside the one-limb type, which becomes `Interval<T, 1>` with a default
  argument so that no existing program changes; the experimental two-limb header is removed when
  the proved type lands (decisions 6 and 7).
- **The work**: ten steps for two limbs (M0 to M9), then a feasibility probe for four limbs (Q0)
  and four steps in outline ([Work breakdown](#work-breakdown)). The four-limb steps are replaced
  by [the generic plan](upward-k.md#work-breakdown) (decision 14).

## Decisions

The owner's decisions of 2026-12-08:

1. **Order.** Two limbs first, landed; then four limbs, which starts with a feasibility probe.
2. **Claims.** Two limbs gets soundness (a canonical result, empty exactly when an operand is,
   containment of the exact range) and a proved width bound. Four limbs gets soundness first; its
   width bound is a later step.
3. **The four-limb fallback.** The exact integer cold path (`unsigned __int128`, the fixed-point
   accumulator) is to be replaced by a simpler fallback built only from operations the proof
   pipeline can express and prove. Wider results in the hard cases are accepted; the benchmarks are
   to be redone.
4. **Phase 0** (this page) starts now; nothing on main changes.

The owner's decisions of 2026-12-08 on the open questions of this page, taken after its first
draft:

5. **The four-limb fallback is F-A**, "keep and normalize", with the header's tightness tests
   removed ([The four-limb fallback](#the-four-limb-fallback)); the longer networks of F-C are not
   built now.
6. **The names** are `kairn::upward::Interval<double, 2>` and `kairn::upward::Interval<double, 4>`,
   the one-limb type becoming `Interval<T, 1>` with a default argument.
7. **The experimental two-limb header is removed at once** when the proved two-limb type lands: no
   alias for one version.
8. **The two-limb implementation starts**, steps M1 to M4 in parallel, on branches; nothing reaches
   main before its gates pass and the owner says so.

The owner's decision of 2026-12-08 on the products' slow path:

9. **The slow path of the two-limb product is the one-limb product.** `upward_mul_special_2` (the
   header's eight candidate products with their special cases, and their lexicographic maximum)
   is replaced by the proved one-limb product of the round-up interval on the first limbs, each
   bound padded with a second limb $+0$. Accepted: for half-line operands and for results that
   overflow, finite bounds have one-limb accuracy, and the results no longer equal the
   experimental header's bit for bit in those cases ([The product](#the-product-two-limbs)).

The owner's decisions of 2026-12-09 on two generated statements that step M7 found false. Each
repair is one property more of an operation, assumed in the one statement that needs it (the
generator's `assumes:` line of the kernel's description); no listing and no generated C++ changes,
and the other 19 statements are what they were. Every machine form has both properties (proved:
`max_sel_nan_ok` and `max_num_nan_ok` in `IeeeUpwardMax.v`, `same_cmp_refl_ok` and
`same_bits_refl_ok` in `IeeeUpwardBits.v`; the interpreter's forms are tested), so they narrow the
operations the model covers, not the shipped code:

10. **The square's statement assumes that the maximum of two NaNs is a NaN**: `max_nl_nan_ok`
    (`IeeeUpwardOperations.v`), on which `max_nl_ok` says nothing. Without it the statement was
    false (refuted by computation, the file then dropped): in binary64, with a maximum that is
    `max_sel` except that it returns $+0$ on two NaNs, the tests of bits for `le0` and `same`
    and one NaN for every operation, the square of the empty state $(\mathrm{NaN}, +0,
    \mathrm{NaN}, +0)$ has the upper head $+0$, which is not a NaN: the result is not empty, and
    I2 fails.
11. **The arrays' product's statement assumes that `same a a` is true for every `a` that is not a
    NaN**: `same_refl_ok`, on which `same_ok` (free on zeros) says nothing for a zero. Without it
    the statement was false: in binary64, with a `same` that is the IEEE comparison except that it
    answers false when its first operand is a zero, `max_sel`, and `le0` and `lt0` by
    comparison, $x = [-3, -(1 + 2^{-52})]$ ($x_{uh} = -(1 + 2^{-52})$, $x_{nh} = 3$) and
    $y = [0, 1 + 2^{-52}]$ ($y_{uh} = 1 + 2^{-52}$, $y_{nh} = +0$), every second limb $+0$: the
    two candidates for the upper bound are $(+0, +0)$ and $(-(1 + 2^{-51}), -2^{-104})$, their
    `lexmax` takes the head $+0$ of the first, but `same` does not see it equal to itself and
    takes the second limb of the other, so the upper bound of the result is $+0 - 2^{-104}$,
    below the product $x \cdot 0 = 0$ of members, and I3 fails (refuted in Rocq on the old
    statement, a file not kept, and traced through the interpreter with that `same`). The
    statement was false also with this assumption, near $\Omega$, by a fault of the listing
    ([open question 7](#open-questions)), which decision 12 repaired.

The owner's decision of 2026-12-09 on the arrays' product:

12. **The arrays' product had a real fault, and is fixed so that such elements take the proved
    scalar product.** Near overflow a candidate of `upward_mul_sel2_2` whose two heads are
    negative (the masks pick it beside the greater candidate) could round its head up to $\Omega$
    with a second limb that is not zero; the lexicographic maximum then returned that pair, which
    is not canonical (I1 failed; the containment held). The counterexample is in
    [open question 7](#open-questions); binary64 operands reach it, and the published 0.5.0's
    experimental two-limb functions on arrays share the fault (step M7d's search, recorded there).
    The repair: the listing's test `ok` also requires the four candidates' heads (`fhu`, `fhn`,
    `khu`, `khn`) below $\Omega$ in magnitude, the test it already applied to the leading
    products, so that such an element takes `upward_mul_2`, as an element with a big leading
    product did. The fast path is otherwise unchanged, and so are the claims: I1 to I5′, I4′ with
    $40u^2$ and $8\eta$ from precision 7, with `same_refl_ok` (decision 11). Why this repair: it is
    the smallest change to the fast path (sixteen operations of tests, an absolute value, a
    comparison and a negation per head and their disjunction; no change to a candidate), and the
    proof uses it as it is: a candidate whose leading product and head are below $\Omega$ is a
    lane in range whatever the signs of its heads (`lane_ok`, `IeeeUpward2MulSel2.v`). The
    alternatives: testing only the two heads of the result would catch the counterexample with
    fewer operations, but would leave inside the lexicographic maximum a candidate that is not an
    upper pair, which the proof's lemma of the maximum excludes (for such a pair the order of the
    heads need not be that of the values): a case to argue apart, not attempted (proposal 12,
    should the cost measured below matter); testing the heads in place of the leading products
    would admit a lane whose leading product overflowed to $-\Omega$ (rounded upward, a product
    below $-\Omega$ is $-\Omega$) while its head came back above it, a lane whose real run passes
    $2^{e_{\max}}$, outside the lane lemma; choosing the candidates by the signs so that every lane
    is of the two kinds that `upward_mul_2`'s proof covers would change more of the listing. Where
    the new test fails the result is `upward_mul_2`'s, which has its own I4′, and the generator's
    counts find no case inside the hypothesis of I4′ that takes it
    ([The products' fast paths](#new-lemmas-by-family)). Its cost, measured: the product on arrays
    takes 12% to 13% more time on the M3 and 8% to 14% more on the EPYC
    ([Measured](#the-arrays-product-after-decision-12-step-m7d)).

The owner's decisions of 2026-12-09 after the probe of a generic number of limbs
(`experiments/upward-k/`):

13. **Rule U4′ is confirmed and kept** ([The rules](#the-rules)). The speed cells over 5% against
    the removed experimental header ([Measured](#measured-step-m5)) and the 8% to 14% cost of the
    repaired arrays' product (decision 12) are accepted.
14. **Four limbs are done by generic theorems**: the networks written and their real-model theorems
    proved once for every number of limbs $k$, instantiated at $k = 4$; the IEEE layer (special
    values, overflow, the bridge) per size. The plan is
    [Four limbs rounded upward, for every number of limbs](upward-k.md); it replaces this page's
    four-limb outline (Q0 to Q4).
15. **A round-up ball is wanted at two limbs only**: `Ball<double, 2>` of the round-up family, not at
    other sizes. Its design is not on this page.

The owner's decisions of 2026-12-09 on the open questions of
[the four-limb page](upward-k.md#open-questions):

16. **The four-limb fallback renormalizes $k - 2$ times** (two passes at four limbs), then normalizes
    to two limbs; this replaces the one pass of decision 5.
17. **No special array-product kernel at four limbs**: the functions on arrays use the operator's
    product kernel element by element.
18. **The width bound's proved constants may be the generic proof's**: no sharper constants proved
    for four limbs only.
19. **The experimental four-limb headers are removed, with no alias,** in the version that lands the
    proved `Interval<double, 4>`.

The owner's decisions of 2026-12-09 and 2026-12-10 during the four-limb work (the four-limb page
says more of each, [Decisions](upward-k.md#decisions)):

20. **The round-up ball is not built now** (2026-12-09).
21. **The width claim of the four-limb sum is the mixed bound** (2026-12-09): each bound's excess
    $E \le D\,(u^k\lvert v\rvert + u^{k+1}(\lvert x\rvert + \lvert y\rvert))$, $v$ the exact bound
    and $\lvert x\rvert$, $\lvert y\rvert$ the operands' magnitudes, since a bound relative to $v$
    alone is false after a cancellation. Proved in the real model for every $k \ge 3$ with no term
    in $\eta$ (step W2, $D_4 = 66176$); not yet in the kernels' statements.
22. **A minimum precision on the four-limb products is accepted** (2026-12-09), only binary32 and
    binary64 being used: precision 4 for `upward_mul_4` and `upward_sqr_4`, as their proof needs
    (they are false at precision 1), none for `upward_mul_num_4`.
23. **The width claim of the four-limb product is $A u^4\lvert v\rvert$ under a condition, with
    containment only outside it** (2026-12-10), since the claim relative to $v$ is false for some
    operands; no change to the code. As decided, the condition was a threshold on the size of the
    result; decision 24 replaces that form.
24. **The product's condition is stated on the operands' limbs, not as a threshold on the size of
    the result** (2026-12-10), replacing the form of decision 23 after the proof showed that the
    threshold announced earlier, near underflow, was wrong: an operand with a limb of the size of
    $\eta$ can break the bound at results of ordinary size. The condition: the heads' product at least
    $\eta/\rho^{k+1}$ ($2^{-866}$ and $2^{-814}$ in binary64 at three and four limbs) and, when
    both second limbs are nonzero with a positive product, the products of a head by a second limb
    at least $16\eta$ (three limbs), $64\eta$ (four limbs) in sum. Under it, step W3 proved in the
    real model $0 \le E \le 768u^3\lvert v\rvert$ and $10752u^4\lvert v\rvert$ from precision 7, at
    every size of the result; not yet in the kernels' statements. The bound is false for the
    generic product from six limbs; five limbs are neither proved nor refuted.

The owner's decisions of 2026-12-10 on the round-up interval of any number of limbs (the four-limb
page says more of each, [Decisions](upward-k.md#decisions) and
[Any number of limbs](upward-k.md#any-number-of-limbs)):

25. **Proved for every $k$, the code generated from the same description, nothing unproved
    shipped** (2026-12-10).
26. **`Interval<T, K>` for any $K \ge 2$ at compile time** (2026-12-10): `K = 2` and `K = 4` keep
    their proved kernels and their types unchanged, every other $K \ge 3$ runs the generic code.
27. **Containment only for the generic product, no width claim** (2026-12-10).
28. **The first version** (2026-12-10): the sum, the difference, the product and the square, the
    operations with a number, the functions on arrays, for `float` and `double`.

The owner's decision of 2026-12-11, in the question dialog:

29. **The default cap on `K` is 8** (2026-12-11): `KAIRN_UPWARD_MAX_LIMBS` is 8 unless a program
    defines it larger ([The cap on `K`](upward-k.md#the-cap-on-k)).

## Proposals

Each is made where the page says so; listed here for review.

1. The operations of the IR and their properties: `sub_ru`, `fma_ru`, `fms_ru`, `min_nl` (property
   `min_nl_ok`), `const max`; the tests `le0`, `lt0`, `same` as section variables with properties
   (`sign_ok`, `same_ok`), printed as the header's tests of bits on arm64.
2. The rule U1′ and its companions ([The rules](#the-rules)) for kernels named `upward_*_2` and
   `upward_*_4`.
3. The product's listing in the form `table`, printed as the form `branch` by a case split; `sel2`
   for the arrays; `sel4`, `lean`, `sloppy` and the forms file dropped from the proved types.
4. The vocabulary of [Values](#values): bound-major arguments, the states of the headers.
5. The width bounds of the probes ($64u^2$, $40u^2$) as the claims, with no effort on sharper
   constants in the first delivery.
6. `IeeeBridgeUp.v`, a bridge for programs rounded upward, and the real-model proofs of the probes
   moved into the library.
7. The refinements F-C of the four-limb fallback as a later, optional step (the fallback itself,
   F-A with the tightness tests removed, is decision 5).
8. The places of [The interface](#the-interface) (the headers `<kairn/upward2.hpp>` and
   `<kairn/upward4.hpp>`); `double` only; MSVC refused, as by the experimental headers (the names
   are decision 6). *(Since version 0.8.0, `float` too: [The interface](#the-interface).)*
9. The gate of the generated code: the same bits as the experimental header on its checks but
   where a product reaches its slow path (there containment of the header's result, decision 9),
   and time within 5% on the benchmark's machines
   ([Generated code and speed](#generated-code-and-speed)).
10. The rule U4′ ([The rules](#the-rules)): no barrier in a kernel that only moves, compares and
    selects, and none on the outputs of `upward_make_2`; a change made by step M5's printer and
    checked by the tests of compositions added when it was merged. Decided: decision 13.
11. The repair of the arrays' product near $\Omega$: its test `ok` also on the four candidates'
    heads ([open question 7](#open-questions)). Decided: decision 12.
12. A cheaper form of that repair, if its cost matters
    ([Measured](#the-arrays-product-after-decision-12-step-m7d)): the test `ok` on the two heads of
    the result (`zmhu`, `zmhn`) in place of the four candidates' heads, five vector instructions per
    two elements instead of twelve in the NEON form. A candidate whose head is $+\Omega$ gives the
    result that head, so the test sees it; one whose head is $-\Omega$ loses the maximum to the
    other candidate unless both heads are $-\Omega$, and its exact product is at most $-\Omega$ (the
    upward chain), so the other candidate still bounds it. The proof would need that case of the
    maximum, with one operand that is not an upper pair; not attempted.

## Values

### Two limbs

The interval $[a, b]$ is two *upper pairs*: $(u_h, u_l)$ with value $u_h + u_l = b$ and
$(n_h, n_l)$ with value $n_h + n_l = -a$; the stored values are the bounds, exactly. In registers,
$H = (u_h, n_h)$ and $L = (u_l, n_l)$, lane 0 the upper bound; in memory $u_h, n_h, u_l, n_l$. A
pair $(h, l)$ is **upper-normalized** when $h = \mathrm{RU}(h + l)$, equivalently $l \le 0$ and
$h + l > \mathrm{pred}(h)$ (`upper_normalized_iff`, `Upward2RealSum.v`).

| State | $(u_h, u_l), (n_h, n_l)$ | Members |
|---|---|---|
| the **empty set** | $u_h$ and $n_h$ quiet NaNs; $u_l$, $n_l$ NaNs or zeros | none |
| a **nonempty interval** $[a, b]$ | each pair upper-normalized with finite limbs and value $b$, $-a$; or $(+\infty, 0)$; $a \le b$ | $a \le x \le b$ |
| among them the **whole line** | $(+\infty, 0), (+\infty, 0)$ | every real number |
| a bound $\pm\Omega$ in its head | second limb $0$ | as the value says |

A head is never $-\infty$; a second limb is never infinite and never a NaN outside the empty set.
A head $-\Omega$ is a finite bound: under the mode upward a value below $-\Omega$ rounds to
$-\Omega$, still an upper bound of it ([README](https://github.com/danielepanozzo/kairn/blob/main/experiments/upward2/README.md),
"Special values"). Consequences, each proved in the real model for finite pairs
(`upper_normalized_order`, `upper_normalized_sign`, `lexmax_correct`, `Upward2RealOrder.v`): the
order of the values of two pairs is the lexicographic order of $(h, l)$; $h \le 0$ exactly when
the value is; $|l| < \mathrm{ulp}(h) \le 2^{1-p}|h|$ for a normal $h$.

### Four limbs

*(Replaced by [Values](upward-k.md#values) of the generic plan, decision 14; kept as the record.)*
The interval is two *upper quadruples*, $(u_0, u_1, u_2, u_3)$ of value $b$ and
$(n_0, n_1, n_2, n_3)$ of value $-a$, in registers $R_i = (u_i, n_i)$, in memory
$u_0, n_0, u_1, n_1, u_2, n_2, u_3, n_3$. The invariant is the two-limb one on each adjacent pair,
$a_i = \mathrm{RU}(a_i + a_{i+1})$ for $i = 0, 1, 2$, equivalent to the strong form
$a_i = \mathrm{RU}(a_i + \dots + a_3)$ (the header's argument, a lemma to prove). The states are the
two-limb ones with four limbs: NaN first limbs for the empty set; $(+\infty, 0, 0, 0)$ for an
unbounded side; zero later limbs after a first limb $\pm\Omega$. Truncation to two limbs, and to
one, is exact and gives the tightest narrower state ($a_1 = \mathrm{RU}(a_1 + a_2 + a_3)$).

### The vocabulary

A new file `proofs/theories/IeeeUpwardVocabulary2.v` *(proposed)*, over `binary_float prec emax`,
beside the one-limb vocabulary. Arguments are bound-major (the upper bound's limbs, then the
negated lower bound's), not the memory order, so that a bound is one argument group:

```coq
(* RU of a real number in the format of the IEEE model with no overflow (FLT, emin = 3 - emax - prec). *)
Definition ru_real (t : R) : R := round radix2 (FLT_exp (ieee_emin prec emax) prec) Zceil t.

(* An upper-normalized pair: finite limbs, h = RU(h + l), and l = 0 at a head of magnitude Omega. *)
Definition upper_pair (h l : float) : Prop :=
  finite h /\ finite l /\ ru_real (val h + val l) = val h /\
  (Rabs (val h) = omega prec emax -> val l = 0).

(* One bound of a two-limb state: an upper pair, or +infinity followed by a zero. *)
Definition upward_bound_2 (h l : float) : Prop :=
  upper_pair h l \/ (h = infinity prec emax false /\ zero l).

Definition upward_empty_2 (uh ul nh nl : float) : Prop :=
  nan uh /\ nan nh /\ (nan ul \/ zero ul) /\ (nan nl \/ zero nl).
Definition upward_nonempty_2 (uh ul nh nl : float) : Prop :=
  upward_bound_2 uh ul /\ upward_bound_2 nh nl /\
  xnonempty (xopp (xval_2 nh nl)) (xval_2 uh ul).
Definition upward_2 (uh ul nh nl : float) : Prop :=
  upward_empty_2 uh ul nh nl \/ upward_nonempty_2 uh ul nh nl.
Definition in_upward_2 (uh ul nh nl : float) (x : R) : Prop :=
  xmember (xopp (xval_2 nh nl)) (xval_2 uh ul) x.
Definition upward_bounded_2 (uh ul nh nl : float) : Prop := finite uh /\ finite nh.

(* Four limbs: the invariant on each adjacent pair, or +infinity followed by zeros. *)
Definition upper_quad (a0 a1 a2 a3 : float) : Prop :=
  upper_pair a0 a1 /\ upper_pair a1 a2 /\ upper_pair a2 a3.
Definition upward_bound_4 (a0 a1 a2 a3 : float) : Prop :=
  upper_quad a0 a1 a2 a3 \/
  (a0 = infinity prec emax false /\ zero a1 /\ zero a2 /\ zero a3).
Definition xval_4 (a0 a1 a2 a3 : float) : xreal :=
  if is_finite prec emax a0 then XFin (val a0 + val a1 + val a2 + val a3)
  else if is_nan prec emax a0 then XNaN else XInf (Bsign prec emax a0).
Definition nan_or_zero (a : float) : Prop := nan a \/ zero a.
Definition upward_empty_4 (u0 u1 u2 u3 n0 n1 n2 n3 : float) : Prop :=
  nan u0 /\ nan n0 /\ nan_or_zero u1 /\ nan_or_zero u2 /\ nan_or_zero u3 /\
  nan_or_zero n1 /\ nan_or_zero n2 /\ nan_or_zero n3.
Definition upward_nonempty_4 (u0 u1 u2 u3 n0 n1 n2 n3 : float) : Prop :=
  upward_bound_4 u0 u1 u2 u3 /\ upward_bound_4 n0 n1 n2 n3 /\
  xnonempty (xopp (xval_4 n0 n1 n2 n3)) (xval_4 u0 u1 u2 u3).
Definition upward_4 (u0 u1 u2 u3 n0 n1 n2 n3 : float) : Prop :=
  upward_empty_4 u0 u1 u2 u3 n0 n1 n2 n3 \/ upward_nonempty_4 u0 u1 u2 u3 n0 n1 n2 n3.
Definition in_upward_4 (u0 u1 u2 u3 n0 n1 n2 n3 : float) (x : R) : Prop :=
  xmember (xopp (xval_4 n0 n1 n2 n3)) (xval_4 u0 u1 u2 u3) x.
Definition upward_bounded_4 (u0 u1 u2 u3 n0 n1 n2 n3 : float) : Prop := finite u0 /\ finite n0.
```

`xval_2`, `xnonempty`, `xmember`, `zero`, `nan`, `finite`, `omega`, `ieee_emin` are those of
`IeeeVocabulary.v` and `IeeeIntervalVocabulary.v`; a head that is NaN makes `xval_2` a NaN, so
`in_upward_2` of the empty set has no member, as for one limb. `upper_pair` states the invariant
on the real values with Flocq's `round` in the format with no largest number, the predicate of the
real-model proofs (`upper_normalized`), so that their lemmas apply unchanged. The real-model
vocabulary of the probes (`canonical`, `mem`, `hi`, `nlo`) moved with them into the library, in
`Upward2RealDefs.v` ([How they are to be proved](#how-they-are-to-be-proved)). The real model
has two forms of `upper_normalized`, both kept from the probes: $h = \mathrm{RU}(h + l)$ in
`Upward2RealSum.v` (the sum), and the same with both limbs numbers of the format in
`Upward2RealDefs.v` (the product and the kernels); `Upward2RealSumKernels.v` connects them.

## The operations of the IR

The two-limb kernels need seven operations and a constant beyond `add_ru`, `mul_ru`, `unord` and
`max_nl`; the four-limb kernels need no others. Each Flocq name was looked up in the source of Flocq 4.2.2,
the release the proofs are built with (`IEEE754/Binary.v`, `IEEE754/BinarySingleNaN.v`), not
taken from memory; the line numbers are of that release.

| IR | Meaning | Flocq 4.2.2, `mode_UP` | x86-64: SSE2, AVX2 + FMA | arm64: NEON |
|---|---|---|---|---|
| `sub_ru a b` | $\mathrm{RU}(a - b)$ | `Bminus`, `Bminus_correct` (`Binary.v` l. 1089): generic in the mode | `_mm_sub_pd` (`SUBPD`), `_mm256_sub_pd` | `vsubq_f64` (`FSUB`) |
| `fma_ru a b c` | $\mathrm{RU}(ab + c)$, one rounding | `Bfma` (l. 1126), `Bfma_correct` (l. 1129; also `BinarySingleNaN.v` l. 2139): generic in the mode | `_mm_fmadd_pd`, `_mm256_fmadd_pd` (`VFMADD…PD`: FMA3, not SSE2) | `vfmaq_f64(c, a, b)` (`FMLA`) |
| `fms_ru a b c` | $\mathrm{RU}(ab - c)$, one rounding | `Bfma … a b (Bopp c)`: `Bfma_correct` and `B2R_Bopp` | `_mm_fmsub_pd` (`VFMSUB…PD`) | `vfmaq_f64(vnegq_f64(c), a, b)`: an exact negation and `FMLA` |
| `min_nl a b` | the smaller, $b$ when $a$ is a NaN ([below](#the-minimum-and-the-tests-of-bits)) | none: Flocq has no minimum or maximum | `_mm_min_pd(a, b)` (`MINPD`) | `vminnmq_f64(a, b)` (`FMINNM`) |
| `le0 a`, `lt0 a` | $a \le 0$, $a < 0$, either answer on a zero or a NaN (property `sign_ok`) | none: a section variable; the IEEE comparison (`Bleb_correct`, `Bltb_correct`, `BinarySingleNaN.v` l. 668, 654) is an instance | `_mm_cmple_pd(a, 0)`, `_mm_cmplt_pd(a, 0)` | `vclezq_s64`, `vcltzq_s64` of the bits |
| `same a b` | $a = b$, either answer on two zeros or a NaN operand (property `same_ok`; the bit test is true on equal NaN bits, the IEEE comparison false) | none: a section variable; `Beqb_correct` (l. 630) for the instance | `_mm_cmpeq_pd(a, b)` | `vceqq_u64` of the bits |
| `const max` | $\Omega$ | the `binary_float` of mantissa $2^p - 1$ and exponent $e_{\max} - p$: Flocq's `Bmax_float` (`Binary.v` l. 1266), `cmax` in `IeeeUpwardOperations.v` | a constant | a constant |

`Bfma_correct` reads, in Flocq 4.2.2: for finite $x, y, z$, with $r = xy + z$, if
$|\mathrm{round}(r)| < 2^{e_{\max}}$ then the result is finite, its value is $\mathrm{round}(r)$ and
its sign follows $r$ (`Bfma_szero` for an exact zero); otherwise the result is
`binary_overflow m (Rlt_bool r 0)`, which with `mode_UP` is $+\infty$ for $r > 0$ and $-\Omega$ for
$r < 0$ (`binary_overflow`, l. 877). So `fma_ru` overflows as `add_ru` and `mul_ru` do. The other
operations the listings use exist and keep their meaning: `neg`, `abs`, `lt`, `le`, `eq`, `and`,
`or`, `not`, `select`, `copy`, `0`, `const inf`, `const nan`, `const up(1/2)` (the radius).

**Why `fms_ru` and not `fma_ru(a, b, neg(p))`.** The product's error term is $\mathrm{RU}(ab - p)$
with $p = \mathrm{RU}(ab)$. Written with `neg(p)`, a value would be the negation of a rounded
result, which rule U3 refuses (compilers rewrite a negation next to a product in ways valid only
under rounding to nearest: arm64's `FNMUL` negates after rounding). `fms_ru` keeps U3 whole: the
negation is inside the operation's meaning, and every machine form computes $ab - p$ with one
rounding (`VFMSUB`; on arm64 `FMLA` of the exact negation, or the scalar `FNMSUB`). The header
writes `fmadd(a, b, neg(p))`, which the compilers emit as these instructions: the same values.

### The minimum and the tests of bits

`min_nl` is specified as `max_nl` is ([The maximum](upward.md#the-maximum)), by a property and
two lemmas, in `IeeeUpwardOperations.v` and `IeeeUpwardMax.v`:

```coq
Definition min_nl_ok (m : float -> float -> float) : Prop :=
  forall a b : float, ~ nan b ->
  (nan a -> m a b = b) /\
  (~ nan a -> (m a b = a \/ m a b = b) /\
               xle (xval (m a b)) (xval a) = true /\ xle (xval (m a b)) (xval b) = true).
```

with `min_sel_ok` (x86's `MINPD a, b`: $a$ when $a < b$, otherwise $b$) and `min_num_ok` (`FMINNM`'s
pseudocode `FPMinNum` on quiet NaNs). The header computes its minima and maxima with `MINPD`/`MAXPD`
on x86 and `FMIN`/`FMAX` on arm64 (`vminq_f64`, `vmaxq_f64`), which return a NaN where either
operand is one; the generated code uses `FMINNM`/`FMAXNM` *(proposed)*, which satisfy the
properties. Every minimum and maximum of the listings either has operands that are not NaN or has a
result that a later select overrides (the sum's specials: a head $+\infty$ makes the bound
$+\infty$, a NaN head makes the set empty), so the outputs are the same bits; the gate checks it.

**Tests of bits.** On arm64 the header writes every comparison as an integer test of the bits,
because Clang under strict floating point turns vector comparisons of doubles into scalar code. Two
kinds occur, and the printers keep the distinction *(proposed)*:

- **Tests equal to an IEEE comparison on every input**, printed as bit tests with no new model:
  `not(lt(abs(a), const max))` (the header's `big`: NaN, infinity or $|a| \ge \Omega$) is an
  unsigned comparison of the magnitude bits with those of $\Omega$; `not(lt(abs(a), const inf))`
  (`nonfinite`) likewise; `unord` as in the one-limb printer.
- **Tests that differ from the IEEE comparison on NaN or on the sign of a zero**: the sign tests
  `le0` and `lt0` (a NaN with its sign bit set reads as negative; $-0$ as negative for `lt0`) and the
  equality `same` of bits ($+0$ and $-0$ differ, two NaNs of the same bits are equal). These are the
  operations `le0`, `lt0` and `same` of the table, whose models are section variables of the
  statements with properties, as `max_nl` is: `sign_ok` (the IEEE answer on every operand that is
  neither a NaN nor a zero, either answer otherwise) and `same_ok` (on two operands that are not
  NaNs, true implies equal values, and equal values that are not zeros imply true; either answer
  when an operand is a NaN). The header's comments argue that each use is right with either answer
  on the excluded operands ("used only where both choices give the same values"); in the proofs this
  becomes the quantification, and the bit tests, the IEEE comparisons and the two-number form are
  instances.
- `eq(a, const inf)` (the header's `ispinf`) and `unord(a, a)` (`isnan`) are exact on every input,
  as bit tests and as comparisons.

## The kernels

### Two limbs

Every public operation of `upward2.hpp` and `upward2_arrays.hpp`, with its kernel. Inputs that are
states are two pair inputs, `x = xh xl` with `xh = xuh xnh` and `xl = xul xnl` (the registers
$H$ and $L$); a number of the program is `t`. So a listing declares a state's limbs in memory order,
the heads then the second limbs ($u_h, n_h, u_l, n_l$), and names them bound-major in its
requirement, `upward xuh xul xnh xnl`; the generated model and the statements take every state
bound-major, `xuh xul xnh xnl`, as [the vocabulary](#the-vocabulary) does, the Rocq printer
permuting the inputs, the outputs of the state a claim names and the arguments and results of a
call.

| Operation | Kernel | Listing |
|---|---|---|
| `x + y` | `upward_add_2` | `add_r`, the form "accurate", below |
| `x - y` | `upward_sub_2` | the same on `y`'s pairs exchanged (a swap: exact) |
| `-x` | `upward_neg_2` | two swaps |
| `x * y` | `upward_mul_2` | the form `table` with a fix-up to `upward_mul_special_2`, printed as `branch` ([The product](#the-product-two-limbs)) |
| (the slow path) | `upward_mul_special_2` | the one-limb product `upward_mul_1` on the first limbs, written out statement for statement, the second limbs $+0$ (decision 9; the header's `mul_special`, eight candidates with `special_candidate` and three `lexmax`, is not transcribed) |
| `x + t`, `t + x`, `x - t` | `upward_add_num_2` | `add_num_r` ($x - t$ as $x + (-t)$, a composition through an exact negation) |
| `t - x` | composition | `upward_add_num_2(upward_neg_2(x), t)`, as the one-limb header composes it |
| `x * t`, `t * x` | `upward_mul_num_2` | `mul_num_r`, a fix-up to `upward_mul_special_2` on $[t, t]$ |
| `sqr(x)` | `upward_sqr_2` | `sqr_r`, a fix-up to `upward_mul_special_2(x, x)` |
| `x += y`, `-=`, `*=` | the kernels above | |
| `Interval()`, `Interval(t)`, `Interval(lo, hi)` | `upward_make_2` | `make_r`: exact selects |
| `empty()`, `whole()`, `from_limbs`, `to_limbs` | none | constants, a load, a store |
| `from_interval(Interval<double, 2>)` | `upward_from_interval_2` | `from_limbs_r`: a Fast2Sum rounded up and the specials |
| `to_interval(x)` | `upward_to_interval_2` | `to_limbs_rn`: a Fast2Sum **rounded to nearest**; a kernel of the two-limb family's files with `rounding: nearest`, the only one (below the table) |
| `from_upward1`, `to_upward1` | `upward_from_upward1_2`, `upward_to_upward1_2` | exact moves |
| `width(x)` | `upward_width_2` | lane 0 of `upward_add_2(x, -x)`: the head |
| `radius(x)` | `upward_radius_2` | `mul_ru(w, const up(1/2))` of the width |
| `lower()`, `upper()` | `upward_bounds_2` | $-n_h$ and $u_h$, a NaN head giving $+\infty$ and $-\infty$ |
| `is_empty()` | `upward_empty_2` | `unord` |
| `certainly_positive()`, `certainly_negative()`, `contains_zero()` | `upward_positive_2`, `upward_negative_2`, `upward_zero_2` | sign tests of the heads |
| arrays `add`, `sub` | `upward_add_2`, `upward_sub_2` | the packed printers on the same listings |
| arrays `mul` | `upward_mul_sel2_2` | the form `sel2` (two candidates per bound, operands by masks) with a fix-up to the element-wise product |
| `abs(x)` | `upward_abs_2` | stage S1 ([below](#the-exact-operations-of-stage-s1)): the bounds compared lexicographically, $(\max(U, N), \min(U, N, 0))$ selected whole |
| `(min)(x, y)`, `(max)(x, y)` | `upward_min_2`, `upward_max_2` | stage S1: each side's bounds compared lexicographically, the lower bounds negated, and selected whole; the empty set after a test |
| `ieee1788::less`, `ieee1788::strictLess` | `upward_rel_less_2`, `upward_rel_strict_less_2` | stage S1: the same comparisons, as masks |
| `is_common()` | `upward_common_2` | stage S1: both heads below $+\infty$ |

That is 21 kernels, every one a listing; none has to wait; stage S1 added the six of its exact
operations (27 in all). `upward_to_interval_2` is the one kernel
that rounds to nearest: the conversion runs outside a scope, and its proof is the existing
Fast2Sum of the default library (`EFT.v`, `IeeeEFT.v`), exact when $|h| \ge |l|$, which an
upper-normalized pair has. It is not a kernel of the default family: it is named `upward_*_2` and
generated with the others into the two-limb family's files (`Upward2Model.v`), with
`rounding: nearest`; rule U1′ allows it only the operations of the default family that round to
nearest (`add`, `sub`) and the exact ones, and its model computes them with `IeeeOperations.add`
and `sub`. Its statement is `same_set` from the state to a canonical default interval
(`interval_2`). The experimental type has no hull, intersection or comparison; they
would be exact kernels on the heads and second limbs, as cheap to prove as the one-limb ones, and
are left out of this plan.

**The forms.** The experiment keeps the forms it measured in
`experiments/upward2/include/kairn/experimental/upward2_forms.hpp`.

| Form | Becomes |
|---|---|
| sum "accurate" (the type's) | `upward_add_2` |
| sum "lean" (`fast_two_sum` in the later steps) | dropped: not the type's sum. Its upper bound and its normalization are proved in the real model for all operands (`add_lean_upper`, `add_lean_normalized`, `Upward2RealSum.v`, already in the probes; the experiment's README calls the normalization only tested); no width bound is proved for it (`add_r_excess` is the accurate sum's) |
| sum "sloppy" | dropped: the error of the second limbs' sum is left out, a looser bound |
| product `branch` (the type's) | the printing of `upward_mul_2` by a case split ([The printers](#the-printers)) |
| product `table` | the listing of `upward_mul_2` |
| product `sel2` | `upward_mul_sel2_2`, the arrays' kernel |
| product `sel4` (AVX2) | dropped: 1.23 to 1.47 times `branch`'s time on one sign (the experiment's README) |
| product `eight` | dropped: the slow path `upward_mul_special_2` is the one-limb product on the first limbs (decision 9) |

### The sum, two limbs

The listing of `add_r`, lane 0 on the left of each pair line, as the one-limb page writes them.
`two_sum(a, b)` is $s = \mathrm{RU}(a + b)$ and $t = \min(\mathrm{RU}(\mathrm{RU}(a - s) + b),
\mathrm{RU}(\mathrm{RU}(b - s) + a))$; `two_sum_nonpos(a, b)` is `fast_two_sum(min, max)`.

```
upward_add_2(x = xh xl, y = yh yl) -> z = zh zl      every pair line acts on (upper | negated lower)
  s   = add_ru(xh, yh)                               two_sum(xh, yh) -> (s, e)
  ra  = sub_ru(xh, s);  ta = add_ru(ra, yh)
  rb  = sub_ru(yh, s);  tb = add_ru(rb, xh)
  e   = min_nl(ta, tb)
  lo  = min_nl(xl, yl); hi = max_nl(xl, yl)          two_sum_nonpos(xl, yl) -> (t, f)
  t   = add_ru(lo, hi); rt = sub_ru(lo, t); f = add_ru(rt, hi)
  c   = add_ru(e, t)
  (v, g)   = two_sum(s, c)                           six statements, as above
  w   = add_ru(f, g)
  (z1, z2) = two_sum(v, w)
  pinf = eq(s, const inf)                            the specials
  zh  = select(pinf, const inf, z1)
  big = not(lt(abs(zh), const max))
  zl  = select(big, 0, z2)
```

Each statement above is a pair line of the IR (one statement per lane, the same operation).
Thirty-one operations per lane. An empty operand gives NaN heads, so `s`, `v`
and `zh` are NaNs, and `zl` is $+0$ (`big` is true on a NaN): the empty state. A head $+\infty$
(an unbounded operand, or an overflow upward) gives `zh` $= +\infty$, `zl` $= +0$. A head that
reaches $\pm\Omega$ gets a zero second limb.

### The product, two limbs

`pair_mul` per lane: $p = \mathrm{RU}(P_hQ_h)$, $e = $ `fms_ru(Ph, Qh, p)`,
$c = $ `fma_ru(Ph, Ql, fma_ru(Pl, Qh, mul_ru(Pl, Ql)))`, $w = \mathrm{RU}(e + c)$, then
`fast_two_sum(p, w)`: ten operations. The case table of the header (`kCases`) names, for each of
the nine cases of the signs of the bounds, which lane of $x$ and which of $y$ each lane of $P$ and
$Q$ takes and where $Q$ is negated. As a listing *(proposed)*:

```
upward_mul_2(x, y) -> z
  bx = le0(xuh) | ax = le0(xnh)          b <= 0, a >= 0 (sign_ok)
  dy = le0(yuh) | cy = le0(ynh)          d <= 0, c >= 0
  (the four masks broadcast to both lanes)
  P  = select by the masks among x, swap(x), bcast0(x), bcast1(x)        the table's lanes
  Q  = select by the masks among y, swap(y), bcast0(y), bcast1(y), then flip by the table's sign
  (p, z1) = pair_mul(P, Q)
  zz = and(not(ax), not(bx), not(cy), not(dy))       both operands contain zero
  ok = and(not(zz), not(big(p)))                     big: NaN, infinite, or |p| >= Omega
  (p2, z2) = pair_mul(bcast1(x), swap(y)); (p3, z3) = pair_mul(bcast0(x), y)
  z4 = lexmax(z2, z3)                                the case x ∋ 0, y ∋ 0
  ok2 = and(zz, not(big(p2)), not(big(p3)))
  z  = select(ok, z1, select(ok2, z4, upward_mul_special_2(x, y)))
```

The fix-up is the rule of the [architecture](../architecture.md): the operations of the first arm
come first, the rest runs only where a mask fails. In the four-limb experiment's measurements the case of
two operands containing zero is 1.8 to 2.1 times the product of one sign, so it stays out of the
first arm; the slow path runs only on special values and at the overflow threshold. The real
model proves this listing's fast path (`mul_branch_correct`, `Upward2RealMulBranch.v`, written as
branches; `mul_table_by_eq`, `Upward2RealMulKernels.v`, shows the selects to be the same case
analysis for every answer of the sign tests); the slow path `upward_mul_special_2` is the one-limb
product, proved, on the first limbs (decision 9, below).

`upward_mul_num_2`, `upward_sqr_2`: the header's `mul_num_r` (one `pair_mul` by $(|t|, 0)$, the
lanes swapped for $t < 0$: a select on `lt(t, 0)`) and `sqr_r` (one `pair_mul` of $(M, m)$ by
$(M, -m)$, $M$ the `lexmax` of the two bounds), each with a fix-up to `upward_mul_special_2`.
`mul_num_r` computes the cross term as `mul_ru(Pl, |t|)` where `pair_mul` with $Q_l = 0$ would
compute `fma_ru(Ph, 0, fma_ru(Pl, |t|, mul_ru(Pl, 0)))`: the same value, a lemma.

**The slow path** (decision 9). `upward_mul_special_2` is the one-limb product of the round-up
interval, `upward_mul_1` ([the one-limb page](upward.md)), on the first limbs $(x_{uh}, x_{nh})$
and $(y_{uh}, y_{nh})$, each bound of its result padded with a second limb $+0$. It is sound for
every canonical state: a head is at least its bound ($h = \mathrm{RU}(h + l)$ makes $l \le 0$), so
the first limbs make a canonical one-limb state containing the operand, NaN heads for the empty
set and $+\infty$ for an unbounded side; `upward_mul_1_correct`, proved for every precision, gives
a canonical one-limb state containing every product, empty exactly when an operand is; and a head
padded with $+0$ is an upper pair whatever it is ($\pm\Omega$ and $+\infty$ included; the one-limb
product never gives $-\infty$), the empty set's second limbs being free. The listing writes
`upward_mul_1`'s statements out, its names kept and its inputs the heads, rather than calling the
one-limb kernel *(proposed)*: rule U1′ stays as it is (a two-limb kernel calls only two-limb
kernels), the printers need no call from one family to another, and the model is
`UpwardModel.upward_mul_1` on the heads padded with $+0$ by computation, a one-line lemma of step
M7 (the generator's tests check that the listing is the one-limb listing statement for
statement, and that its model takes the one-limb model's NaN functions and maximum). Its claim is
`tight=none`: I1 to I3 and I5′, for every precision, and no distance to the exact range. Its
bounds are those of the exact range of the first limbs' intervals rounded outward, one-limb
accuracy: argued, not claimed, each within $((1 + 2u)^3 - 1)\lvert v\rvert + \eta \approx
6u\lvert v\rvert + \eta$ of the bound $v$ of the exact range. Its callers keep I4′ because,
inside its hypothesis, they do not reach it from precision 4 on
([the products' fast paths](#new-lemmas-by-family)).

Compared with the experimental header on its checks (`gen/tests/upward2_compare.py`, removed with
that header in step M8, whose last run is in [Measured](#measured-step-m5); 2000 cases of
each class of `experiments/upward2/tests/check.cpp` and every pair of its special values, in the
header's native form and in plain doubles, on an Apple M3 Max and on an AMD EPYC 7452): the cases
where a product does not reach its slow path have the header's bits. Where it does (8120 of the
four products' 90 432 cases on the Apple M3 Max, 8169 on the AMD EPYC 7452, whose standard
library draws other operands; all of the class of huge bounds or of the special values), both
results contain the exact range, about half of them have the header's bits, and the listing's
contains the header's but for some 3600 results where a bound of the header's is infinite and the
listing's finite (an overflowing product among the header's candidates). Of the bounds of that
group, the some 500 that are finite with an exact bound between $2^{-969}$ and $\Omega$ in
magnitude (most others overflow) are beyond the header's by a median of $0.75u$, a 99th
percentile of $3.4u$ to $3.8u$ and at most $5.5u$, relative to the exact bound ($u = 2^{-53}$). Called directly on every class (the header's
`mul_special`), the slow path's finite bounds are beyond the header's by a median of $2u$ and at
most $5.8u$, and some, near the underflow threshold, inside the header's by at most $8\eta$ (each of
the header's candidates rounds several terms there, the one-limb product one product).

### Four limbs

*(Replaced by [The networks](upward-k.md#the-networks) of the generic plan, decision 14: the
generic sum and product in place of the header's networks; kept as the record.)* Every public
operation of `upward4.hpp` has a two-limb counterpart with the same shape; the
kernels are the same list with `_4`, the conversions `from_upward2`, `to_upward2` (exact moves)
added, and `to_interval` written as `upward_to_interval_2(upward_to_upward2_4(x))`. At the level of
detail the code allows:

| Kernel | Fast path (the header's network) | Tests of the header | Fallback ([below](#the-four-limb-fallback)) |
|---|---|---|---|
| `upward_add_4`, `upward_sub_4` | `qadd_accurate`: `two_sum_cascade` of the heads, `two_sum_nonpos` of the later limbs, `renorm5_sum` | invariant; deep cancellation | F-A |
| `upward_add_num_4` | the same with $y = (t, 0, 0, 0)$ | the same, $t$ infinite or NaN | F-A, the whole line for such a $t$ |
| `upward_mul_4` | `qmul` (22 products) on the case table's operands; two candidates and `qmax` where both contain zero | invariant; exactness of two steps; $|p| \ge 2^{-860}$; `big(p)` | F-A |
| `upward_mul_num_4` | the product network by $(|t|, 0, 0, 0)$ | the same | F-A |
| `upward_sqr_4` | `qsqr` (14 products) | the same | F-A |
| `upward_width_4`, `upward_radius_4` | the head of the sum of $U$ and $N$ | as the sum | F-A of the sum |
| `upward_make_4`, the conversions, the predicates, `upward_bounds_4` | exact | none | none |
| `upward_from_interval_4` | `peel` of each bound of the default type: three Fast2Sum steps rounded up | none | none |
| arrays `add`, `sub`, `mul` | the same networks, packed; `mul` by masks with the second candidates in packs that need them | per element | element-wise through the type |

`from_interval` and the product's case choice need no fallback: `peel` is exact when the bound's
expansion fits in four limbs and an upper bound otherwise (every step rounds up), and its result is
upper-normalized by its construction (every limb is the rounding up of the exact rest), which the
proof must establish where the header only argues it. The form `sloppy` of the sum is dropped
*(proposed)*: its excess under cancellation is relative to $|x| + |y|$ and reached
$3.8 \cdot 10^{15}\,u^4$ in the checks, and the measured gain is 6 to 24% of the sum's time. The
forms of `upward4_forms.hpp` (`tested`, `cascade4`, `warm`, `inexact`, `sel2`, `sel4`, `table`,
`sqr_sel`) stay experiment files.

### The exact operations of stage S1

Stage S1 gives the round-up intervals of two and four limbs the operations of IEEE 1788 that
select or compare bounds of the same side (the owner's decision of 2026-12-14: the list of
operations on every Kairn type): `abs`, `(min)`, `(max)`, `ieee1788::less`,
`ieee1788::strictLess` and `is_common()`. Each is one kernel per number of limbs,
`upward_abs_2` to `upward_common_2` (listings in `gen/kernels/`) and `upward_abs_4` to
`upward_common_4` (written by `gen/kairn_gen/upward_k.py` from functions of $k$), each exact and
proved in the IEEE model on all values, every precision (`IeeeUpward2Order.v`,
`IeeeUpward4Order.v`). What they rest on, and the choices of the work:

1. **A comparison of two bounds is lexicographic.** Two canonical bounds of the same side compare as
   the lexicographic order of their limbs, each limb compared by an IEEE comparison: for two upper
   pairs this is `upper_normalized_order` (`Upward2RealOrder.v`), for upper expansions of $k$
   limbs `lexlt_iff` (`UpwardKRealInvariant.v`); the bound $(+\infty, 0, \dots)$ is above every
   finite one (its head is above every finite head) and equal to itself (its later limbs are
   zeros); zeros of both signs compare equal. Lexicographic comparisons are exact, so none of the
   kernels reads `min_nl`, `max_nl`, `le0`, `lt0` or `same`, and their statements assume no
   property of those functions.
2. **A lower bound through its negation.** Rule P2 (an operand of a pair line is one register)
   forbids comparing lane 0 of `x` with lane 1 of `y` in one line, so the listings compare the
   registers $(u_i, -n_i)$ of the two operands, as `upward_min_1` does at one limb: the negations
   $(-n_0, -n_1, \dots)$ compare lexicographically as the values $-n = a$ do, an IEEE comparison of
   two negations being the reversed comparison, exactly (the NaN of a negation, `nan_opp`, is a
   variable of the statements, and a NaN reaches comparisons only, which are false).
3. **A bound is selected whole.** `(min)` and `(max)` select each bound with one mask for all its
   limbs, from one operand, so the result's bounds are bounds of the operands, canonical as they
   are; `abs` selects $\max(U, N)$ for lane 0 and $\min(U, N)$ for lane 1, raised to
   $(0, 0, \dots)$ when its head is above 0 (a head compares with 0 as its value does,
   `upward_bound_sign`), so the result is $[\mathrm{mig}, \mathrm{mag}]$. An empty operand: the
   heads are NaNs, every comparison false, and `abs` passes the NaN heads on; `(min)` and `(max)`
   select the empty set after a test (`unord`), with later limbs $+0$.
4. **The masks.** `less`: $a \le c$ and $b \le d$, the two lexicographic comparisons of a pair line;
   `strictLess`: $(a < c$ or $a = -\infty)$ and $(b < d$ or $d = +\infty)$, an infinite bound told
   by its head; both true for two empty sets and false for one, as IEEE 1788 and the one-limb
   kernels say. `is_common()`: both heads below $+\infty$, false for the empty set (NaN heads).

The other exact operations of the one-limb type of stage S1 are left out at two and four limbs, with
their evidence in [What stage S1 leaves out](#what-stage-s1-leaves-out).

### What stage S1 leaves out

Of the one-limb type's exact operations of stage S1, the intervals of two and four limbs do not have
`precedes`, `strictPrecedes`, `is_singleton()`, `magnitude()`, `mignitude()` and the five integer
roundings; each is a function whose body fails to compile with a message that says so
(`api.upward2.reject.no_is_singleton` and the others). The assessment made with the one-limb operations, checked here, holds for
the first three and needs a correction for the rest. The evidence, labelled as on the rest of this
page:

1. **`precedes`, `strictPrecedes`: the exact sign of a sum of limbs of two sides.** `precedes(X, Y)`
   is $b \le c$, the upper bound of $X$ against the lower bound of $Y$, and the state holds $c$ as
   the upper pair $N_Y$ of $-c$. A negated upper pair $(-n_h, -n_l)$ has a second limb at least zero,
   so it is not upper-normalized, and the lexicographic order of $(u_h, u_l)$ against
   $(-n_h, -n_l)$ is not the order of the values: $U = (1 + 2^{-52}, -255 \cdot 2^{-60})$ and $N =
   (-1, -2^{-60})$ both stand for $1 + 2^{-60}$, and the heads differ (*argued*; and *measured*: a
   scratch probe of stage S1, exhaustive over the upper pairs of a 3-bit format with heads of
   magnitude in $[\tfrac14, 4]$, finds the lexicographic answer wrong on 1168 of 1982464 pairs of
   bounds, and on 12224 of 24760576 at 4 bits). What decides is the sign of $b - c = (u_h + n_h) + (u_l + n_l)$, a sum of four limbs.
   *At two limbs it has a short exact algorithm* (a choice of the work, not built):
   $d = \mathrm{RU}(u_h + n_h)$, then $s = \mathrm{RU}(\mathrm{RU}(d + m) + M)$ with $m$ and $M$ the
   smaller and the larger of the two second limbs; `precedes` is $s \le 0$ and `strictPrecedes`
   $s < 0$ (with the cases of the empty set and of infinite heads). Every operation rounds up, so
   $s \ge b - c$ always; where $b - c \le 0$ with $u_h > -n_h$, the heads are adjacent numbers
   ($b > \mathrm{pred}(u_h)$ and $c < \mathrm{succ}(-n_h)$), so $d = u_h + n_h$ is exact (the gap
   between them), both second limbs are in $(-d, 0]$, $m \le -d/2$, so $d + m$ is exact (Sterbenz's
   lemma), and the last sum of two numbers has the sign of its exact value. The same probe checks
   both answers against exact rationals on every pair of those bounds, finite ones: no difference
   at 3 bits (1982464 pairs) or at 4 bits (24760576 pairs). It needs a new kernel per relation and a new proof (Sterbenz's lemma
   in the IEEE model, the gaps around an upper pair's head): about two to four days at two limbs.
   *At four limbs no such algorithm is known here:* $b - c$ is a sum of eight limbs, the published
   ways to the exact sign of a sum (Shewchuk's expansion arithmetic and adaptive predicates) rest on
   the error of a sum being a number, which rounding to nearest gives and rounding upward does not
   ($\mathrm{RU}(1 + 2^{-2p}) = 1 + 2^{1-p}$, whose error $2^{-2p} - 2^{1-p}$ needs $p + 1$ bits); a
   kernel would run under rounding to nearest, with statements in that model, which the family does
   not have, or need a cascade of Sterbenz steps that is not worked out. An estimate: one to two
   weeks, and the generic $k$ after it.
2. **`is_singleton()`: the same sign.** $a = b$ is $(u_h + n_h) + (u_l + n_l) = 0$ for the state's
   own two pairs. At two limbs it is `precedes(X, X)` for a nonempty $X$ ($b \le a$ with $a \le b$),
   the algorithm above with $y = x$, and as cheap; at four limbs, as `precedes`. A chain of sums
   rounded up is sound ($s \le 0$ proves $a = b$) but not complete at four limbs: the later limbs'
   sums need not be exact, and an overshoot answers false for a singleton.
3. **`magnitude()`, `mignitude()`: a result type, not a comparison.** That assessment groups the
   mignitude with the relations, which it is not: $\mathrm{mag}\,X$ and $\mathrm{mig}\,X$ are exactly
   the bounds of `abs(X)`, which the proved `upward_abs_2` and `upward_abs_4` compute (a lexicographic
   maximum of $U$ and $N$, and the smaller raised to zero). What is missing is the type of the
   number they return. The one-limb type returns the bound, a `T`, exactly; at two limbs the bound is
   an upper pair, which `T` holds only rounded, and which is not a canonical `Expansion<T, 2>` (that
   is normalized to nearest; the conversion is a renormalization under rounding to nearest, exact by
   Fast2Sum, and a statement in that model). Three ways, for the owner to choose: `T` rounded
   outward, `abs(X).upper()` for the magnitude ($\mathrm{RU}(\mathrm{mag}\,X)$) and
   `abs(X).lower()` for the mignitude ($\mathrm{RD}(\mathrm{mig}\,X)$), two proved kernels and no
   new proof, but a meaning that differs from one limb's; `Expansion<T, 2>` (`<T, 4>` is experimental
   and unverified, the owner's decision of 2026-12-14), exact, with the conversion's new statement;
   or none, `abs(X)` being the exact answer as an interval.
4. **The integer roundings: an algorithm on an upper pair, not a comparison.** That assessment
   says they compare a bound with a negated bound; they do not: $\lfloor a\rfloor = -\lceil N
   \rceil$, so each bound is the rounding of its own upper pair. For an upper pair $(h, l)$ whose head
   is not an integer, $\lfloor h + l\rfloor = \lfloor h\rfloor$ and $\lceil h + l\rceil = \lceil
   h\rceil$ (no number lies strictly between $\mathrm{pred}(h)$ and $h$, and integers of magnitude
   up to $2^p$ are numbers); where it is an integer, the result is $h$ plus the rounding of $l$,
   renormalized where that rounding reaches the gap below $h$. So each rounding is a new listing on
   pairs with its cases (`round` and `roundeven` have the ties), and a new statement of
   `encloses_interval` with a set the claims of several limbs cannot write yet (`floor(x)`), and new
   proofs: about two to three days for the five at two limbs, a week at four limbs (the case of an
   integer head propagates limb by limb).
5. **The generic $k$.** The kernels of `kairn/upward_k.hpp` are printed from one description for every
   $k$, `gen/kairn_gen/upward_generic.desc`, whose entry points return states; the six exact
   operations of stage S1 would need entry points that return masks, recursive lexicographic
   comparisons over lists in that description, statements of a new form in
   `proofs/gen/UpwardKStatements.v` (a mask, not `in_upward_k`), and proofs over lists for every $k$:
   none of it comes for free, which is the condition the owner set for any number of limbs. Not
   done; an estimate of three to five days. `sqr`, `width` and `radius` are not missing there: the
   generic type has them (`upward_sqr_k`, and the width and the radius from `upward_sub_k`).

These are choices of the work and estimates, not the owner's decisions; the report of stage S1
carries them.

## The four-limb fallback

*(Superseded by [The invariant, its test and its fallback](upward-k.md#the-invariant-its-test-and-its-fallback)
of the generic plan, which carries F-A to every number of limbs and asks whether it renormalizes
once or twice at four limbs; the measurements below are kept as the record.)*

### What needs one

The header's rule, "a term is never dropped, only rounded up", makes every fast path an upper bound
for **all** finite operands with no overflow, with no lemma of exactness: a two-sum or fast two-sum
$(s, t)$ rounded up has $s + t \ge a + b$ for any numbers; `two_sum_cascade` is an upper bound with
no lemma (its comment's chain); every fused operation rounded up is at least its exact value; the
only terms left out are errors of sums rounded up. And one structural fact, easy to prove and used
twice below: **every later limb the networks produce is at most zero**. The error of a sum rounded
up is never positive whatever the operands: with $s = \mathrm{RU}(a + b) \ge a + b$, $a - s \le -b$,
so $\mathrm{RU}(a - s) \le -b$ ($-b$ is a number) and $\mathrm{RU}(\mathrm{RU}(a - s) + b) \le 0$; the
cascade's $c_k$ likewise; and every later limb is a rounding up of a sum of such errors and of later
limbs of canonical operands. So:

- the tests of **exactness** (two steps of `renorm4_mul`, and those of the forms that mix signs), of
  **underflow** ($|p| \ge 2^{-860}$) and of **deep cancellation** (a first limb below $2^{-48}$ of the
  larger head) protect the tightness only;
- the test of the **invariant** (`normal()`) is needed for soundness: the result must be canonical
  (I1), the product chooses its case by the signs of the first limbs, which is right only for
  canonical operands, and `qmax` picks the greater of two candidates correctly when the chosen one
  satisfies the invariant and the other's later limbs are not positive (at the first limb $i$ where
  they differ, with $X_i$ and $Y_i$ the sums of the limbs from $i$ on,
  $X_i > \mathrm{pred}(x_i) \ge y_i \ge Y_i$);
- the **special values** (empty, unbounded, $0 \cdot \infty$) and **overflow** need their own
  answers, as in the two-limb type.

So the fallback must produce a canonical upper bound where the invariant test fails, and the right
answer on special values; how tight it is decides the widths of the hard cases only.

### Candidates

**F-A, keep and normalize** *(proposed)*. Lane by lane (each lane is a bound, and the listing's
selects are per lane):

1. the header's network; the lane is kept if it satisfies the invariant with a first limb below
   $\Omega$ (and, for a product, a leading product below $\Omega$);
2. otherwise, for a sum, `renorm4_sum` of the result once more (an upper bound of an upper bound,
   its later limbs not positive), kept if the invariant holds;
3. otherwise, if the result's limbs are finite, its **two-limb normalization**: the listing of
   `upward_add_2` on the pairs $(z_0, z_1)$ and $(z_2, z_3)$, padded with two zeros. The two-limb sum
   is an upper bound and upper-normalized for any finite operands (`add_r_upper`,
   `add_r_normalized`, `Upward2RealSum.v`), so the padded quadruple is canonical. For the
   product's case where both operands contain zero, each candidate is normalized this way and
   then `qmax` takes the greater: both are canonical, so the choice is right;
4. otherwise (a special value, an overflow, a NaN in the network): the **two-limb kernel on the
   truncated operands**, padded: truncation computes nothing and, the later limbs of a canonical
   operand being not positive, gives upper-normalized pairs whose values are upper bounds, a wider
   interval; and the two-limb kernels answer every special value (their own proofs).

Sound by the facts above, with no integer arithmetic. Its slowest path is three two-limb sums or
products and one renormalization, against cold paths of 165 to 924 ns today (the experiment's
README); the fast path loses the tightness tests. Neither time was measured for this page.

A padded result $(h, l, 0, 0)$ of a canonical pair is canonical: $l = \mathrm{RU}(l + 0)$ and
$0 = \mathrm{RU}(0 + 0)$. The two lanes may come from different steps; each is a canonical bound
of its own, and an empty operand sends both lanes to step 4 (its first limbs are NaNs).

**F-B, truncate on any failed test.** Where any of the header's tests fails, the two-limb kernel on
the truncated operands, padded, for both lanes. Sound for the reason of step 4. Its widths are those
of two limbs of the operands: under a cancellation, everything below $2^{-106}$ of the operands is
lost; below $2^{-860}$ and near overflow, results are $2^{-106}$ relative.

**F-C, longer networks for the hard cases** (not measured). Straight-line listings behind a fix-up,
for the widths only: (i) a sum under deep cancellation as a distillation of the eight limbs (the
heads cancel exactly by Sterbenz's lemma and every later two-sum has an exact error, its operands
not being positive) with more levels kept and two renormalizations; (ii) a product below $2^{-860}$
computed on an operand scaled by an exact power of two, the quadruple scaled back limb by limb
rounded up and renormalized; (iii) the same downward near overflow; (iv) the width of a narrow
interval: $u_0 + n_0$ is exact when the bounds are within a factor two, and the six later limbs, all
not positive, sum with exact errors. Each needs only the upper-bound chain and the invariant test
for soundness; its value is in the widths, which the later width bound would state.

**F-D, through the default `Interval<double, 2>`.** Convert, compute with the default kernels, convert
back. The conversion to the default type needs rounding to nearest, so each fallback writes the
mode twice; the widths are F-B's (two limbs), and the composition crosses a change of rounding
mode that no statement covers as one. Dominated by F-B.

**Recommended: F-A** now; the items of F-C as later, optional steps, when the four-limb width bound
is taken up (decision 2) and only for the cases a client meets; F-B and F-D not.

### Measured

A prototype of F-A and F-B on the header's own networks
(`experiments/upward4-fallback/`, whose program includes the checks' program
`experiments/upward4/tests/check.cpp` for its exact arithmetic and judge, and copies its classes of
operands), 200 000 cases per class, on an Apple M3 Max with Apple clang 21 at `-O2` (the NEON form),
on 2026-12-08. Every result of F-A
and F-B, on every class, contained the exact range and was canonical; no width was below the exact
one. The excess of a bound over the exact one in $u^4 = 2^{-212}$ relative to that bound (median, 99th
percentile, largest; "H" is the header, with its exact cold path):

| Class | sum H | sum F-A | sum F-B | F-A's paths (steps 1, 2, 3, 4) |
|---|---|---|---|---|
| cancellation, 30 to 210 bits | 0, 1.8, 9.2 | 0, $1.9 \cdot 10^{64}$, $2.5 \cdot 10^{86}$ | 0.16, $1.2 \cdot 10^{96}$, $2.0 \cdot 10^{136}$ | 81.9%, 11.4%, 6.7%, 0 |
| the same, relative to the operands' largest head | 0, 1.9, 9.2 | 0, 2.0, 9.2 | 0.12, $2.2 \cdot 10^{32}$, $3.2 \cdot 10^{32}$ | |
| partial cancellation, 1 to 48 bits | 0, 1.5, 6.3 | 0, 1.5, 24 | 0, $6.9 \cdot 10^{46}$, $5.1 \cdot 10^{50}$ | 100%, 0, 0, 0 |
| huge (near overflow) | 1.0, 7.9, 12 | 1.0, 7.9, 12 | 1.0, 7.9, $2.3 \cdot 10^{32}$ | 99.99%, 0, 0, 0.012% |

| Class | product H | product F-A | product F-B | F-A: a lane through step 4 |
|---|---|---|---|---|
| huge (near overflow) | 4.4, 31, 78 | 5.9, 32, 78 | 7.5, $5.3 \cdot 10^{32}$, $1.1 \cdot 10^{33}$ | 73% |
| tiny ($2^{-1074}$ to $2^{-800}$) | 11, $2.1 \cdot 10^{62}$, $6.6 \cdot 10^{63}$ | $1.0 \cdot 10^{13}$, $1.7 \cdot 10^{63}$, $6.6 \cdot 10^{64}$ | $2.3 \cdot 10^{32}$, $7.3 \cdot 10^{62}$, $1.3 \cdot 10^{64}$ | 0 |
| any kind, $2^{\pm 500}$ | 6.4, 42, $3.4 \cdot 10^{40}$ | 6.5, $2.8 \cdot 10^{3}$, $7.0 \cdot 10^{41}$ | 6.5, $1.6 \cdot 10^{32}$, $7.8 \cdot 10^{40}$ | 0 |
| gaps $2^{0}$ to $2^{-1000}$, $x > 0 > y$ | 6.8, $3.2 \cdot 10^{42}$, $2.3 \cdot 10^{59}$ | 7.4, $2.4 \cdot 10^{44}$, $2.3 \cdot 10^{59}$ | 7.4, $1.8 \cdot 10^{44}$, $2.3 \cdot 10^{59}$ | 0 |

On every other class (the benchmark's operands, points, narrow, wide, around zero, zeros, limbs with
gaps, magnitudes apart, results of earlier operations, the gaps of $2^{-20}$ to $2^{-300}$) F-A
took step 1 on every case and gave the header's statistics, its fast path being the header's.

**The width** (`width(x)`, the head of $U + N$), in units of $2^{-52}$ of the exact width: the header
is at most 1 everywhere (the rounding up, or one number above). F-A, the head of its sum: the same
on the classes of wide intervals, around zero, zeros and the benchmark's; on narrow intervals
($2^{-20}$ to $2^{-200}$) median 0, 99th percentile $1.2 \cdot 10^{11}$; on points, median
$1.3 \cdot 10^{16}$; on the mixed classes, 99th percentile $5 \cdot 10^{17}$ to $4 \cdot 10^{21}$
(their points and narrowest intervals). F-B: median $4 \cdot 10^7$ even on the benchmark's
operands, 99th percentiles up to $3 \cdot 10^{49}$ elsewhere.

What this says. F-A keeps the header's widths wherever the header's fast path held, which is every
case but the deep cancellations, the products below $2^{-860}$ and the overflow threshold; near the
limits of the header's tests it is a little wider (a cancellation of nearly 48 bits: $24\,u^4$
against $6.3$; products near overflow: median $5.9\,u^4$ against $4.4$); under deep cancellation
its excess stays within $9.2\,u^4$ of the operands (the header's is within $9.2\,u^4$ of the
result), so the result loses the bits the cancellation exposes; a width of an
interval narrower than about $2^{-150}$ of its bounds is no longer the rounding of the exact width
but an upper bound within about $10\,u^4$ of the bounds. These are the "wider results in the hard
cases" of decision 3. F-B is much worse wherever it acts, on the benchmark's widths included. The
times were not measured: the gate of step Q0 measures them.

## Statements

### Where they are

The two-limb kernels get generated files of their own, as the one-limb ones did:
`proofs/gen/Upward2Model.v`, `Upward2Statements.v`, `Upward2Audit.v` *(proposed)*, importing
`IeeeUpwardOperations.v` (with the new operations), `IeeeUpwardVocabulary2.v` and the bridge. The
existing generated files stay byte for byte the same; the audit's allowed axioms do not change; no
`Axiom`, `Parameter`, `Admitted` or `admit`. The section variables of a statement are the NaN
functions of the operations it uses and the functions with properties (`max_nl`, `min_nl`, `le0`,
`lt0`, `same`, with `max_nl_ok`, `min_nl_ok`, `sign_ok`, `same_ok`), as for one limb; the square's
also assumes `max_nl_nan_ok` and the arrays' product's `same_refl_ok` (decisions 10 and 11).

### Two limbs: I1 to I5

The sum, in the shape of `upward_add_1_spec`, I4 replaced by a width bound:

```coq
Definition upward_add_2_spec : Prop :=
  forall (prec emax : Z) (prec_gt_0_ : Prec_gt_0 prec)
         (prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax)
         (nan_plus nan_minus : nan2 prec emax) (nan_abs : nan1 prec emax)
         (min_nl max_nl : binary_float prec emax -> binary_float prec emax -> binary_float prec emax)
         (min_nl_ok_ : min_nl_ok prec emax min_nl) (max_nl_ok_ : max_nl_ok prec emax max_nl),
  (6 <= prec)%Z ->
  forall xuh xul xnh xnl yuh yul ynh ynl : binary_float prec emax,
  upward_2 xuh xul xnh xnl ->
  upward_2 yuh yul ynh ynl ->
  let '(zuh, zul, znh, znl) :=
    Upward2Model.upward_add_2 prec emax nan_plus nan_minus nan_abs min_nl max_nl
      xuh xul xnh xnl yuh yul ynh ynl in
  let X := in_upward_2 xuh xul xnh xnl in
  let Y := in_upward_2 yuh yul ynh ynl in
  let A := 64 * (bpow radix2 (- prec)) ^ 2 in
  let B := 16 * bpow radix2 (ieee_emin prec emax) in
  upward_2 zuh zul znh znl /\                                                   (* I1 *)
  (upward_empty_2 zuh zul znh znl <->
   upward_empty_2 xuh xul xnh xnl \/ upward_empty_2 yuh yul ynh ynl) /\           (* I2 *)
  (forall x y : R, X x -> Y y -> in_upward_2 zuh zul znh znl (x + y)) /\       (* I3 *)
  (upward_bounded_2 xuh xul xnh xnl -> upward_bounded_2 yuh yul ynh ynl ->
   forall lo hi : R,
   range_lower (range_2 Rplus X Y) (XFin lo) ->
   range_upper (range_2 Rplus X Y) (XFin hi) ->
   Rabs lo <= bpow radix2 (emax - 1) -> Rabs hi <= bpow radix2 (emax - 1) ->
   upward_bounded_2 zuh zul znh znl /\
   lo - (- (val znh + val znl)) <= A * Rabs lo + B /\
   (val zuh + val zul) - hi <= A * Rabs hi + B) /\                              (* I4' *)
  (upward_bounded_2 zuh zul znh znl ->
   forall z : R, range_2 Rplus X Y z -> Rabs z <= omega prec emax).             (* I5' *)
```

This is the generated statement (`proofs/gen/Upward2Statements.v`), word for word but the
comments; the generator's tests compare the two. The NaN function of `abs` is bound because the
sum's specials compute $|z_h|$. In words: I1 to I3 as for one limb; **I4′**, for bounded operands
whose exact range is within half
the overflow threshold, the result is bounded and each of its bounds is outside the exact one by at
most $A|v| + B$, $v$ that bound, with $A = 64u^2$, $B = 16\eta$; **I5′**, a bounded result means a
range within $\Omega$. I4′ and I5′ are weaker than the one-limb I4 and I5, which say "exactly
rounded" and "bounded exactly when": the two-limb result is not the tightest pair, and near $\Omega$
a bound may become $+\infty$ while the exact one is finite (a bound within the excess of $\Omega$
may round past it, and a bound above $\Omega$, which the default type holds as $\Omega$ and a positive
second limb, has no upper-normalized pair: the experiment's README, "Special values"). The
threshold $2^{e_{\max} - 1}$ is a choice that keeps the proof of boundedness short; any threshold
below $\Omega/(1 + A) - B$ would do.

The others:

| Kernel | Statement |
|---|---|
| `upward_sub_2`, `upward_neg_2` | the sum's with `x - y`; the negation exact (the bounds are the operand's, exchanged) |
| `upward_mul_2`, `upward_mul_sel2_2` | the sum's with `x * y`, $(7 \le p)$, $A = 40u^2$, $B = 8\eta$, the binders of `mul_ru`, `fma_ru`, `fms_ru`, `max_nl`, the sign tests the kernel uses, each with `sign_ok` (a property of one test: `(le0_ok_ : sign_ok prec emax le0)`), and `same` with `same_ok`; for `upward_mul_sel2_2` also `same_refl_ok`, `same a a` true for every `a` that is not a NaN (decision 11). The members being real numbers, $[0, 0] \cdot X = [0, 0]$ for every nonempty $X$ is part of I3 and I4′ (their proofs need the lemma [below](#new-lemmas-by-family) that in range the product takes its fast path). `upward_mul_sel2_2`'s statement was false near $\Omega$, by a fault of its listing, repaired (decision 12; [open question 7](#open-questions)) |
| `upward_mul_special_2` | I1 to I3 and I5′ of `x * y` only, for every precision (`tight=none`, decision 9: no distance to the exact range), with the binders of `upward_mul_1` (`nan_mult`, `nan_opp`, `nan_const`, `max_nl` with `max_nl_ok`) |
| `upward_add_num_2`, `upward_mul_num_2` | the operand $y$ replaced by the number $t$ (`in_number_1 t`): I2 `upward_empty_2 z <-> upward_empty_2 x`; I4′ for a finite $t$ (the product's with the lemma of its fast path) |
| `upward_sqr_2` | `range_1 (fun x => x * x)`, $A = 40u^2$, $B = 8\eta$, and `max_nl` with `max_nl_ok` and `max_nl_nan_ok`, the maximum of two NaNs a NaN (decision 10) (its proof needs the lemma [below](#new-lemmas-by-family) that in range the square takes its fast path) |
| `upward_width_2`, `upward_radius_2` | the claim kind `width` *(proposed)*, with the sum's $A$, $B$: NaN for the empty set; $+\infty$ for a nonempty unbounded $x$; for a nonempty bounded $x$ of width $W = (u_h + u_l) + (n_h + n_l)$, $W \le w$ as extended reals, and where $W \le 2^{e_{\max}-1}$, $w$ finite and $w \le \mathrm{RU}(W + AW + B)$. The radius (`half`): $W/2 \le r$, and in the same range $r \le \mathrm{RU}(\mathrm{RU}(W + AW + B)/2)$ |
| `upward_make_2` | `makes_interval` *(proposed form)*: the result canonical; for two values that make a nonempty interval, the bounds are the two values and both second limbs are zeros; for a NaN, or the same infinity twice, the whole line $(+\infty, 0), (+\infty, 0)$; for reversed bounds, the empty set |
| `upward_from_upward1_2`, `upward_to_upward1_2` | `same_set` from one limb; for `to_upward1`, `encloses` with tight rounded bounds (the heads are the roundings of the bounds) |
| `upward_from_interval_2` | the page's description: each bound becomes the upper pair whose head is its rounding outward and whose second limb is the rest rounded outward (the same bound when that rest is a number), a bound above $\Omega$ becomes $+\infty$ and a head $\pm\Omega$ loses its second limb, as the header says. **Claimed and proved** (step M6b, `IeeeUpward2Exact.v`; [open question 6](#open-questions), settled): `encloses_interval` with I1 to I3, I5′ and I4′ with $A = 4u^2$, $B = 0$, each bound within $4u^2\lvert v\rvert$ of the exact one under the threshold $2^{e_{\max}-1}$, stronger than the $A = 8u^2$, $B = \eta$ first proposed. The description itself is proved beside the generated statement (`upward_from_interval_2_pairs`): where the rounding upward of a bound $v$ is below $\Omega$ in magnitude, the result is $(\mathrm{RU}(v), \mathrm{RU}(v - \mathrm{RU}(v)))$, the least upper pair at or above $v$. The conversion is not exact: the rest $v - \mathrm{RU}(v)$ is not always a number (in binary64 the bound $1 + 2^{-1074}$ becomes $(1 + 2^{-52}, -2^{-52} + 2^{-105})$), and rounding it costs at most $2u^2\lvert v\rvert$; a head $\pm\Omega$ under the threshold needs precision 1, where it costs at most $\lvert v\rvert = 4u^2\lvert v\rvert$ |
| `upward_to_interval_2` | rounding to nearest (`rounding: nearest`, in the two-limb family's files): `same_set`, the default interval canonical (`interval_2`), empty exactly when the state is, with the same members and, for a nonempty state, the same bounds as extended real numbers |
| `upward_bounds_2` | `encloses_interval` to a default interval of one limb with tight rounded bounds *(proposed form)*: the result (the listing's $(-n_h, u_h)$) canonical (`interval_1`), empty exactly when the state is, containing every member, its bounds $\mathrm{RD}(\mathrm{lo})$ and $\mathrm{RU}(\mathrm{hi})$ for a nonempty state (`xrd`, `xru`), and for a bounded state bounded exactly when the range is within $\Omega$ |
| the predicates | exact, the claim kind `certain`: `upward_positive_2`: `m = true <-> nonempty /\ forall x, in x -> 0 < x`, and so on; `upward_zero_2` *(proposed form)*: `m = true <-> in_upward_2 x 0` (false for the empty set, which has no member); `upward_empty_2`: `m = true <-> upward_empty_2 x` |

**The constants.** $64u^2$ and $40u^2$ are what the probes proved, now in the library
(`add_r_excess`, `Upward2RealSum.v`; `pair_mul_excess`, `Upward2RealExcess.v`); the measured
largest excesses are $6u^2$ for sums and $16u^2$ for products (the experiment's README), so the
proved constants are about 10 and 2.5 times the measured.
Sharper constants are **not worth the effort in the first delivery** *(proposed)*: at $2^{-100}$
relative the difference is invisible to every use measured so far, and a sharper proof (an error
analysis of each of the four two-sums instead of a bound per stage) would cost a step of its own,
with no change to the code. A later client need reopens it.

### Four limbs: soundness

*(Replaced by [Claims](upward-k.md#claims) of the generic plan, decision 14; kept as the record.)*
`upward_add_4_spec` and the others: I1, I2, I3 and I5′ in the shape above, with
`upward_4`, `in_upward_4`, `upward_bounded_4` and the binders of the operations used, and no I4′
(decision 2). A later width bound takes the shape of I4′ with, for the sums under F-A, the operands'
magnitude in place of the bound's, $\mathrm{excess} \le A_4(|x| + |y|) + B_4$, since a deep
cancellation is not refined (measured: $9.2\,u^4$ of the operands at most), and for the products
$A_4|v| + B_4$ with $B_4$ a small multiple of $\eta$ that covers the products below $2^{-860}$; with
the refinements of F-C, the sum's bound could become relative to $|v|$.

## The rules

The rules U1 to U7 of the one-limb family ([The rules](upward.md#the-rules)) apply, with these
changes *(proposed)*:

- **U1′. The family.** A kernel `upward_*_2` or `upward_*_4` may use, besides U1's operations,
  `sub_ru`, `fma_ru`, `fms_ru`, `min_nl`, `le0`, `lt0`, `same`, `const max` and `const up(1/2)`, and
  calls of other upward kernels. No other constant: in particular the four-limb header's constants
  $2^{-48}$ and $2^{-860}$ belong to tests that the fallback removes. The one-limb kernels keep U1 as it
  is (so its listings and files do not change); the new operations are refused in every other family.
- **U3′.** "A rounded result" means a result of any of the five operations that round.
- **U4′. Barriers.** *(A change made by step M5's printer and checked by tests of compositions when
  it was merged; decided, decision 13.)* U4's barriers ([Barriers](upward.md#barriers)) on
  every input and output of a kernel, but none in a kernel that only moves, compares and selects (no
  arithmetic, no sign change, no call: `upward_empty_2`, `upward_positive_2`, `upward_negative_2`,
  `upward_zero_2`, `upward_neg_2`, which swaps lanes, `upward_to_upward1_2`,
  `upward_from_upward1_2`), none on the outputs of a kernel that rounds nothing, calls nothing and
  changes a sign only to clear a zero (`upward_make_2`, whose inputs keep theirs: its $-lo$ is
  printed `0 - lo` in a register and `lo == 0 ? 0 : -lo` in the two-number form), and none on an
  input that a kernel does not read. Which barrier serves the purposes of each one left out is said
  below the list.
- **U5′.** The operands of `max_nl` and `min_nl` are results of rounded operations or lanes of
  inputs, so that every NaN reaching them is quiet. Since the properties say nothing when the second
  operand is a NaN, a proof must show that such a result is overridden later (the sums' minimum of two
  NaN errors, for an empty operand, is: the head is a NaN whatever the error is).
- **U8 (new). Contraction.** `-ffp-contract=off` stays not required
  ([Contraction](upward.md#contraction)): the one-limb argument was that no product feeds a sum.
  The two-limb listings have many such pairs, and the four-limb networks more: every two-sum of a
  product, `fast_two_sum(p, w)` with `h = add_ru(p, w)` and `r = sub_ru(p, h)`, and the product by a
  number's `add_ru(e, mul_ru(Pl, abs t))`. Counted on the listings with their calls inlined, a
  product reaching a sum directly or through `neg`, `abs`, `select` or `copy`
  (`rules.contraction_products`): 12 pairs in `upward_mul_2`, 6 in `upward_mul_num_2`, 20 in
  `upward_mul_sel2_2`, 4 in `upward_sqr_2`, and none in the kernels without a product nor in the
  slow path `upward_mul_special_2`, whose one-limb product sums no product (decision 9; the
  header's eight candidates had 16, counted again in each caller). A compiler that fuses such a
  pair computes a different value (still an upper
  bound, but not the listing's), so the printer puts a barrier on every product that feeds a sum
  other than through `fma_ru` or `fms_ru`, and the object-code check verifies the absence of
  contraction under `-ffp-contract=fast`, as for one limb. The experimental headers have no such
  barrier; whether a compiler contracts there was not checked for this page.

**The barriers U4′ leaves out**, and which barrier serves each purpose of U4's instead *(proposed
with U4′, and decided with it, decision 13)*:

- *No fold at compile time in rounding to nearest, no merge across a change of mode, no move across
  the scope's writes.* What these kernels compute is exact, the same in each mode the environment
  allows (upward inside a scope, to nearest outside), so no fold, merge or move changes it; every
  operation that rounds is in a kernel that rounds, each input and output of which keeps its
  barrier.
- *Nothing fused into a kernel's first operation, no negation folded into a product (U3).* A kernel
  that rounds and reads one of these outputs has a barrier on that input, so a product of the program
  passed through `upward_make_2` or a conversion is not fused into its first operation; the
  negation of `upward_neg_2` is a swap of lanes, no operation a compiler can fold; and the inputs of
  `upward_make_2` keep their barriers, so a product of the program is neither contracted into its
  `0 - lo` nor negated by a negated multiplication.
- *What the program computes from these outputs* is its own arithmetic, under the options
  ([Contraction](upward.md#contraction)), as with any value. The one negation that reaches it with no
  barrier is the $-lo$ of `upward_make_2` in the two-number form, which a compiler under the options
  does not fold into a product of the program (`upward_bounds_2`, whose output $-xnh$ is a negation,
  keeps its barriers).

The barriers left out cost the throughput loops of the callers their unrolling and their loads as
operands, and, on the joined outputs of `upward_make_2`'s branches, GCC the loads of its constants
out of its callers' loops (the reasons step M5 gave). The tests are the 45 compositions of
`gen/tests/upward2_compositions.inc`: each output without a barrier given to every kernel that
rounds and reads a pair, products of the program given to `upward_make_2`, to the conversion from one
limb and to the kernels with a number, a negation given to a product, and a product the program
computes from `upward_make_2`'s $-lo$; compiled in every form at `-O2` and `-O3` with each contraction setting
by GCC 13 and 16, Clang 18 and Apple clang 21, bit for bit the interpreter's kernel by kernel
(`test_upward2_cxx.py`; also with Clang without `-frounding-math`, but for the compositions in which
the program computes a product of its own, which needs the options), and with no fused, reassociated
or negated multiplication that the listings and the program do not have (`objcode.py --upward2`,
`-O0` to `-O3`). Controls: with every barrier compiled out, the object-code check fails with GCC 13,
GCC 16 and Apple clang 21 (a product contracted into a sum, rule U8, in `upward_mul_num_2` and the
five compositions that call it; Clang 18 contracted nothing), and without `-frounding-math` Apple
clang's results differ from the interpreter's on 1 360 lines in NEON and 254 in the two-number form,
compositions among them. With only the barriers on the kernels' inputs taken out, every check passes
with the four compilers, which contracted and folded nothing across the kernels there: what those
barriers protect is argued above, not shown by a failing control. (Without `-frounding-math`, Clang
18 on x86-64 computes the program's own `-(a * b)` in a scope as `(-a) * b`, with the barriers or
without them: the program's code needs the options.)

## How they are to be proved

### What exists

| Where | What it proves | Model |
|---|---|---|
| `experiments/upward2/proofs/X2Sum.v` (1000 lines) | `upper_normalized_iff`; `fast2sum_first_exact` (the first step of Fast2Sum exact under any rounding that is a `Valid_rnd`, the BGM17 result); `sub_up_exact`; the upper bound, the sign of the error and the normalization of `two_sum`, `fast_two_sum`, `two_sum_nonpos` (whose error is exact); `add_r_upper` and `add_r_normalized` for all real operands (`add_r_correct` collects them); `add_r_excess` ($p \ge 6$): $z_h + z_l - (x + y) \le 64u^2|x + y| + 16\eta$; the sum with a number, lane by lane | real numbers, $\mathrm{RU}$ in `FLT_exp` (gradual underflow, no overflow), the fast path |
| `product/X2Defs.v` … `X2Excess.v` (1556 lines) | the transcription of the fast path of `mul_r` (form `branch`); `upper_normalized_order`, `_unique`, `_sign`, `lexmax_correct`; `fast2sum_up_exact`, `pair_mul_upper`, `_normalized`, `_correct`, `pair_mul_tight` ($p \ge 7$); the corner lemmas and `mul_branch_correct` (a canonical result containing the exact range, every case of signs); `pair_mul_excess` ($p \ge 7$): $0 \le z_h + z_l - PQ \le 40u^2|PQ| + 8\eta$; `X2Audit.v` prints their axioms | the same |
| `proofs/theories/IeeeUpward*.v` | the one-limb vocabulary, `add_ru`, `mul_ru`, `max_nl` and its instances, the statements of the one-limb kernels | IEEE (`binary_float`) |
| `proofs/theories/IeeeBridge.v` | `run_sim`: a run of `add`, `sub`, `fma`, `neg` rounded to nearest with finite inputs has every IEEE value finite exactly when every real value is in range, and then equal to it; `bridge_f2s` | both, rounding to nearest |
| Flocq 4.2.2 | `Bplus_correct`, `Bminus_correct`, `Bmult_correct`, `Bfma_correct`, `binary_overflow`, `Bcompare_correct`, the Sterbenz lemma (`sterbenz`), `Mult_error.mult_error_FLT` (the error of a rounded product is a number when the product does not underflow, any rounding); `Plus_error` is for rounding to nearest only | both |
| MR22 ([references](phase0/references.md#mr22)) | the JMP17 algorithms, rounding to nearest, `FLX` (no underflow) | not used: no lemma carries over to rounding upward; the probes were written anew |

The probes are a proof of the fast paths of the two-limb sum and product in the real model with
gradual underflow and no overflow. They do not cover the special values, overflow, the slow path,
the signs of zeros, the square, the conversions, the width, the arrays, or anything of four limbs.

**Where the proofs are now** (steps M1 to M4, M4b, M6 and M7 of the
[Work breakdown](#work-breakdown)). The probes are in the library, built by the CI, with their
statements unchanged:
`proofs/theories/Upward2RealSum.v` (from `X2Sum.v`), `Upward2RealDefs.v`, `Upward2RealOrder.v`,
`Upward2RealPairMul.v`, `Upward2RealMulBranch.v` and `Upward2RealExcess.v` (from `product/X2Defs.v`
… `X2Excess.v`); two new files of the same model add the kernels: `Upward2RealSumKernels.v` (the
sum, the difference, the negation, the sum with a number, the width and the radius on registers
of two lanes, with I4′) and `Upward2RealMulKernels.v` (the product in the form `table` of its
listing, equal to the form `branch` for every answer of the sign tests, the product by a number
and the square, with I4′). The operations of [the table](#the-operations-of-the-ir) are defined in
`IeeeUpwardOperations.v`; their values on all operands, the constant $\Omega$ and the upward
chain are in `IeeeUpwardOps2.v`, the instances of `sign_ok` and `same_ok` in `IeeeUpwardBits.v`
and those of `min_nl_ok` in `IeeeUpwardMax.v`. The bridge is `IeeeBridgeUp.v`
([below](#the-two-models)). The generator (step M4) writes the 21 listings'
`proofs/gen/Upward2Model.v`, `Upward2Statements.v` and `Upward2Audit.v` in the vocabulary of
`IeeeUpwardVocabulary2.v`. **All 21 kernels have the theorem of their generated statement**,
with exactly that statement as its type, in the IEEE model on all values, and
`Upward2Audit.v` checks each: the six of the sum family (the sum, the difference, the negation,
the sum with a number, the width and the radius) in `IeeeUpward2Sum.v` (step M6a; the lemma of
magnitudes in `IeeeUpward2SumMag.v`, one lane on all values in `IeeeUpward2SumLane.v`, and the
lemma of I1 to I5′ that the other kernels' proofs share, `upward2_arith_facts` with its forms for
two states, a state and a number, and one state, in `IeeeUpward2SumFacts.v`); and ten others, the
constructor, the four conversions and the bounds (`IeeeUpward2Exact.v`) and the four predicates
(`IeeeUpward2Predicates.v`), on the facts about the states, their bounds and upper pairs in
`IeeeUpward2Facts.v` (step M6b); and the five products (step M7): the slow path
`upward_mul_special_2` (`IeeeUpward2MulSpecial.v`: its generated model is
`UpwardModel.upward_mul_1` on the heads, each bound padded with a second limb $+0$, by
computation, and the one-limb theorem gives its statement), the product `upward_mul_2`
(`IeeeUpward2Mul.v`; one lane of the product in `IeeeUpward2MulLane.v`: a lane in range computes
the real model's `pair_mul` exactly, and the listings' `lexmax`), the product by a number
`upward_mul_num_2` (`IeeeUpward2MulNum.v`, its lanes in `IeeeUpward2MulNumLane.v`), the square
`upward_sqr_2` (`IeeeUpward2Sqr.v`) and, after the repair of its listing (decision 12, step M7d),
the arrays' product `upward_mul_sel2_2` (`IeeeUpward2MulSel2.v`: a candidate whose leading product
and head pass the test is a lane in range whatever the signs of its heads, so it computes the real
model's `pair_mul`; the listing's `lexmax` of two such pairs is the real model's, a zero head
against a negative one included, by `same_refl_ok`; the masks pick, by the signs, candidates
whose greater, and lesser negated, bound every product of members, the corner lemmas of the
probes; elsewhere the result is `upward_mul_2`'s, and its theorem applies). The refutation of the
old statement, `IeeeUpward2Sel2False.v`, was dropped with the repair; its counterexample is in
[open question 7](#open-questions).
`IeeeUpward2Glue.v` joins one of them to the bridge as the example the proofs repeat:
`upward_add_2` is a run of the bridge's program, and where no value of its real run reaches
$2^{e_{\max}}$ its outputs have the values of `add_2` of `Upward2RealSumKernels.v` (each second
limb zero where its head is not below $\Omega$, the listing's specials), to which `add_2_correct`
then applies. For it the bridge's real run writes a minimum or maximum of two real numbers as
`Rmin` or `Rmax`, so that the run computes past the minima that feed later sums. Step M4b replaced
the products' slow path (decision 9): `upward_mul_special_2` is the one-limb product on the first
limbs, its statement I1 to I3 and I5′ for every precision.

### The two models

A statement is about the generated model (`Upward2Model.v`: `binary_float` values, the B-operations
with `mode_UP`, the selects); the probes are about real numbers. The bridge between them is new
*(proposed)*: **`IeeeBridgeUp.v`**, for straight-line runs of `add_ru`, `sub_ru`, `mul_ru`, `fma_ru`,
`fms_ru`, `neg`, `abs`, `min_nl`, `max_nl`, the comparisons and `select`:

> if every input is finite and every value of the real run (each operation rounded up in `FLT_exp`)
> is below $2^{e_{\max}}$ in magnitude, then every value of the IEEE run is finite and has the real
> run's value, and every comparison has the real run's answer.

One direction only. `IeeeBridge.v`'s `run_sim` is an equivalence, which fails under rounding upward:
a negative overflow gives $-\Omega$, a finite number, so an IEEE run can be finite while the real
run is out of range. The selects and minima make the bridge a little longer than `run_sim`: a
comparison of two equal real values agrees with the IEEE one because `Bcompare_correct` compares
values (so $+0$ and $-0$ compare equal); `min_nl` and `max_nl` agree through their properties on
finite values; `le0`, `lt0` and `same` agree through `sign_ok` and `same_ok` except on zeros, where
the listing must not care, which each kernel's proof shows (the header's comments argue it per use).

Each kernel's theorem then splits into:

1. **In range** (the operands' and the result's heads below a threshold; a lemma of magnitudes per
   kernel shows that no intermediate value of the real run then reaches $2^{e_{\max}}$): the bridge,
   then the real-model theorem of the probes. This gives I1, I3 and I4′.
2. **Out of range, special values**: directly in the IEEE model, through the listing's selects. The
   tool is one general lemma *(proposed)*, the **upward chain**: an operation rounded up on finite
   operands is never a NaN and its result is at least the exact value in the extended reals (an
   overflow is $+\infty$ or $-\Omega$, both above). With it, each kernel shows that every path to the
   output either gives an upper bound or is overridden by a select (a head $+\infty$, a NaN head of
   the empty set, the slow path), and that the overridden values may be anything, including the
   $-\infty$ and NaN that a sum $x - (+\infty)$ produces inside the listing.

### New lemmas, by family

| Family | Real model (from the probes, or new) | IEEE model (new) | Risk |
|---|---|---|---|
| sum, difference, negation, the sum with a number, width, radius (two limbs) | the probes' `add_r_*`, `add_num_lane_*` as they are; the width as the sum of $x$ and $-x$ (I4′ of the sum with $v = $ the width) | the bridge; the specials (`pinf`, `big`), the empty set; the magnitudes lemma; the minima's NaN case | **low**: the real part is proved, the rest is the one-limb kind of case analysis on a listing of 31 operations |
| product, square, product by a number (two limbs) | the probes' `pair_mul_*`, `mul_branch_correct`; new: the square ($M$ the `lexmax` of the bounds, $(M, m) \cdot (M, -m)$, the probes' corner lemmas on one operand), the product by a number (the cross term `mul_ru(Pl, abs t)` equal to `pair_mul`'s), the listing's selects equal to the probes' branches | the bridge; the fix-ups; **the slow path is the one-limb theorem** (decision 9): `upward_mul_special_2` is `UpwardModel.upward_mul_1` on the heads padded with $+0$ (by computation), the first limbs make a one-limb state containing the two-limb one, and a head padded with $+0$ is an upper pair, so `upward_mul_1_correct` gives I1 to I3, and its I3 with the finite bounds gives I5′; **the fast-path lemmas** (below): inside the hypothesis of I4′ the product, the square and the product by a number do not reach the slow path | **low to medium**: no case analysis of the slow path is left; the fast-path lemmas are magnitudes of the heads through the fix-ups' tests in the IEEE model |
| arrays (two limbs) | none new: `upward_mul_sel2_2` is two candidates per bound chosen by masks, the probes' corner lemmas | the masks, the fix-up to the element-wise product | **low**, the page said; in fact its statement was false near $\Omega$, where a candidate's lane rounded past the test of its leading product ([open question 7](#open-questions)): a fault of the listing, repaired by testing the candidates' heads too (decision 12), then proved (step M7d, `IeeeUpward2MulSel2.v`) |
| conversions, constructors, predicates, bounds (two limbs) | `from_limbs_r`: the probes' `fast_two_sum_*` on the default type's canonical pair ($|l| \le \mathrm{ulp}(h)/2$, so Fast2Sum applies) | exact moves; the default family's `to_limbs_rn` from `IeeeEFT.v` | **low** |
| four limbs, sum | new: the upward chain of `two_sum_cascade`, `renorm5_sum`, `renorm4_sum` (inequalities only); every later limb $\le 0$; the strong form of the invariant from the pairwise one; F-A's steps | as for two limbs, with F-A's selects; the special values by the two-limb kernel on the truncated operands (its own theorem; truncation computes nothing) | **medium**: long listings (several tens of operations per lane, estimated), but no lemma of exactness |
| four limbs, product and square | new: the upward chain of `qmul` (22 products) and `qsqr` (14), every later limb $\le 0$; the case table and `qmax` for canonical candidates with tails $\le 0$ | as above | **medium**: the case analysis of the corners is the two-limb one with four limbs; the listings are over a hundred operations per lane (estimated) |
| four limbs, width bound (later) | the exactness of the cascade (the BGM17 lemma below), the tightness of the networks: an analysis that does not exist for quad-double arithmetic rounded upward | | **high**: no published error bound exists for these networks under any rounding; QD's are pen-and-paper, for rounding to nearest, and partly empirical |

**The products' fast paths.** The proofs of `upward_mul_2`, `upward_mul_num_2` and
`upward_sqr_2` (step M7) need one lemma more each: **where the range is within the bound's
hypothesis (each bound of the exact range at most $2^{e_{\max}-1}$ in magnitude), the product
takes its fast path** (`upward_mul_sel2_2`'s proof needs none: where its own test fails its
result is `upward_mul_2`'s, which has I4′ by that product's theorem). The slow path has the
one-limb product's accuracy, not I4′'s (decision 9), and for the square it is
`upward_mul_special_2` on $x$ and $x$, which treats them as independent operands: there a state
containing 0 gives a negative lower bound. The lemma is false at precisions 1 and 2: in the format
of precision 2 with $\eta = 2^{-3}$ and $\Omega = 12$ ($e_{\max} = 4$), $x = [-2.5, 0.5]$ has
the exact range $[0, 6.25]$, within $2^{e_{\max}-1} = 8$, yet its heads round up so far that the
leading product reaches $\Omega$, the slow path runs, and the result is $[-1.5, 12]$, whose lower
bound is $1.5 > A \cdot 0 + B = 1$ below the exact one (the generator's runs found it, below the
claims' minimum precision, 7). The argument that it holds
from precision 4 on: the fix-ups test only leading products, each the product of the heads of two
bounds (or of a head and the number $t$); a head is below its bound over $1 - 2^{1-p}$ in
magnitude, so a product of two heads is below $2^{e_{\max}-1}/(1 - 2^{1-p})^2$, which is at most
$\mathrm{pred}(\Omega) = 2^{e_{\max}}(1 - 2^{1-p})$ when $(1 - 2^{1-p})^3 \ge 1/2$, from precision
4 on; then no leading product is big, and a fast path's mask holds whatever the tests of signs
answer. That argument is not proved. Proved, from precision 7 (the statements' minimum), in step
M7: the lemma for the product (`fast_path`, `IeeeUpward2Mul.v`), the square (`sqr_fast_path`,
`IeeeUpward2Sqr.v`: $M$'s value is $\max(\mathrm{hi}, -\mathrm{lo})$ and $m$'s is $0$, $-\mathrm{lo}$
or $\mathrm{hi}$, so both leading products are products of heads whose exact products are squares
of members) and the product by a number (in `IeeeUpward2MulNum.v`), all through
`heads_product_not_big` (`IeeeUpward2MulNumLane.v`): two heads whose second limbs are small
against them ($\lvert l\rvert \le 2u\lvert h\rvert$, which upper pairs and their negations have),
whose pairs' exact product is at most $2^{e_{\max}-1}$ in magnitude, have a product rounded upward
below $\Omega$ in magnitude. The generator's tests count the cases inside the hypothesis
that reach the slow path (`SlowPath` in `gen/tests/test_upward2.py`, every case through the
heads, which are all the fix-ups read, in every machine form of the operations they read). On
every case of the formats of precision 1 to 3 (to 4 for the square and the product by a number),
cases reach it at precisions 1 and 2 only: for `upward_mul_2` and `upward_mul_sel2_2` 1 510 804 of
the 12 927 468 inside the hypothesis on the format of precision 2 with $q_{\max} = 2$, for the
square 462 of 1862 there (the example above among them), for the product by a number 2086 of
125 182; none of the 326 214 386 cases of the products of two states on the format of precision 3
with $q_{\max} = 1$, none of the square's and the product by a number's to precision 4. Nor any of
50 000 samples close to the limit (each operand's larger bound within a factor 2 of what the
limit allows) of each product on each format of precision 3 to 8 of the runs. Since decision 12
the counts include the cases in which the arrays' product takes its fix-up for its candidates'
heads alone, its leading products passing their test (`on the heads`, required to be none from
precision 4 on): none, on any format, in every machine form, on every case of the formats of
precision 1 and 2 above and on the samples close to the limit (`fp:7:-12:1`, the format of the
counterexample of [open question 7](#open-questions), among them).

**Risks in common.** (1) The generated models of the four-limb kernels are long; a statement over a
listing of over a hundred operations per lane is slow to check if the proof unfolds it. The proofs must be
written against the real-model functions of the probes' style and connected by the bridge once, not
by unfolding the generated model step by step; a feasibility probe (step Q0) measures this before the
work is split. (2) The signs of zeros: the IEEE model's results can be $-0$ where the real model has
$0$, and the bit tests `same` and `lt0` see the difference; every use must be shown indifferent, as
the one-limb product's seed is.

### The literature relied on

| Result | Used for | Source | Proof status |
|---|---|---|---|
| Fast2Sum's first step exact under any faithful rounding, gradual underflow included | the normalization of every pair | [BGM17](phase0/references.md#bgm17) | proved: `fast2sum_first_exact`, `Upward2RealSum.v` |
| Sterbenz's lemma | `sub_up_exact`, the cancelling heads | Flocq `sterbenz` | proved (Flocq) |
| The error of a rounded product is a number when the product does not underflow | the product's error term $\mathrm{RU}(ab - p)$ | Flocq `Mult_error.mult_error_FLT` | proved (Flocq), any rounding, with the underflow hypothesis the probes discharge or bound by $\eta$ |
| AccurateDWPlusDW (JMP17 Alg. 6), DWTimesDW3 (JMP17 Alg. 12) | the shapes of the two-limb sum and product | [JMP17](phase0/references.md#jmp17), [MR22](phase0/references.md#mr22) | the shapes only: their bounds are for rounding to nearest; the round-up versions and their bounds are proved anew in the probes, now `Upward2RealSum.v`, `Upward2RealPairMul.v` and `Upward2RealExcess.v` |
| The error of a sum rounded up is a number when the exponents differ by at most $p - 1$ | the tightness of the four-limb heads' sum (the cascade's exact split) | [BGM17](phase0/references.md#bgm17), as quoted by Yang et al., arXiv:2404.05948, Lemma 3.7 | pen-and-paper; **not needed for soundness**; to prove for the four-limb width bound |
| VecSum and renormalization | the four-limb networks | [ORO05](phase0/references.md#oro05), [JMMP16](phase0/references.md#jmmp16) | the shapes only; soundness under rounding upward needs only the upward chain |
| Quad-double sum and product | the four-limb networks | [QD](phase0/references.md#qd) | the shapes only, no code taken; their tightness is unproved for rounding upward |

No code is reused. MR22 (MIT) and ExpFloat (MIT) are the closest developments and may be read for
their proof structure; Flocq is LGPL v3 or later and a build-time dependency of the proofs only, as
today.

## Generated code and speed

### The printers

Beyond the operations of the [table](#the-operations-of-the-ir), each printed in every form as the
table says (the two-number form: `a - b`, `std::fma(a, b, c)`, `std::fma(a, b, -c)`,
`a < b ? a : b`, and comparisons), and the barriers of rule U8:

1. **Fused tests.** `not(lt(abs(a), const max))` prints as one comparison (x86 `_mm_cmp_pd` with
   `_CMP_NLT_UQ` on the magnitude; arm64 an unsigned comparison of the magnitude bits), as the
   header's `big`; `le0`, `lt0`, `same` print as the header's bit tests on arm64 and as comparisons
   with zero or equality elsewhere.
2. **Case-split printing.** A select whose mask is a broadcast of a scalar test of lanes (the
   product's four sign tests) prints, in the register form, as a branch on the scalar test with the
   select resolved in each arm; the operations an arm does not use are left out of it, as the scalar
   printer already does for fix-ups ([the architecture](../architecture.md)). This turns the listing
   of the form `table` into the code of the form `branch`. The packed printers keep every select as a
   blend (the arrays' `sel2`).
3. **Cold functions.** A fix-up whose other arm is a call of a kernel (`upward_mul_special_2`, the
   four-limb fallbacks) prints that kernel as a function of its own marked cold and never inlined,
   as the header's `KAIRN_DETAIL_COLD`.
4. **Four limbs.** Registers of four pairs; a kernel's quadruple inputs are four pair inputs. Nothing
   new in the IR: a quadruple is four pairs, as a pair is two scalars.

### The gate

*(Proposed.)* For every kernel whose algorithm is the experimental header's (all of two limbs; the
four-limb fast paths), the generated type is **bit for bit the experimental type** on its checks'
classes (the checks of `experiments/upward2/tests/` and `experiments/upward4/tests/` run against
both, with the forms NEON, SSE with FMA, AVX2 and two numbers; for two limbs, `upward2_compare.py`
until step M8 removed the header it compared), apart from the signs of zero results
and NaN payloads, which no claim compares. The four-limb kernels differ where F-A acts; there the gate
is the exact checks' soundness (every result canonical and containing the exact range) and the
widths of [Measured](#measured) on the same classes. **Time**: within 5% of the experimental header,
the median of the benchmark's repetitions for each kernel and each kernel of the benchmark, on an
Apple M3 Max (Apple clang, GCC) and an AMD EPYC 7452 (GCC, Clang), the compilers of the experiment
READMEs; the four-limb fallbacks' times are measured and reported, not gated (decision 3 asks that the
benchmarks be redone). A kernel outside the margin is a finding to report before the step lands, not
a failure to hide.

### Measured (step M5)

On the tree where step M5 joined the proofs (2026-12-09). **Bits**: the compiled runners are the
interpreter's byte for byte in every form, the compositions of the kernels included
([The rules](#the-rules), U4′); the object code has the counts of the listings, with no contraction,
at every level with GCC 13 and 16, Clang 18 and Apple clang 21 ([testing](../testing.md), "The
round-up interval"); and on the classes of the experiment's checks (`upward2_compare.py --generated`,
271 409 cases per compiler and form, NEON or SSE and two numbers) the generated kernels are the
experimental header's bit for bit off the products' slow path, and on it (16 877 cases, 16 897 with
GCC 13) contain the exact range and the header's result.

**Times.** The benchmark `x2g` (`bench/x2_gen.cpp`, in `kairn-bench-up-O2` and `-O3` with
`KAIRN_BENCH_UPWARD2`) times each operation of the experimental header (`hdr`) and the generated
kernel (`gen`), and the functions on arrays, on the same operands in the same run, after checking
that they agree bit for bit. `--reps 31`, three runs per level at `-O2` and three at `-O3`: an Apple
M3 Max with Apple clang 21 and GCC 16 (not pinned, each run after the one-minute load average fell
below 3), and an AMD EPYC 7452 with GCC 13 and Clang 18, one logical CPU of the second socket
pinned but **not with its SMT sibling idle**: that day every core of the machine had a logical CPU
busy with other work (a load average of about 70), the pinned CPU's sibling among them, so two sets
of three runs were taken there, and its times are not of the protocol (they should be taken again
on an idle machine). A ratio is `gen` over `hdr`, each the median of the repetitions, taken
within a run; a cell is the median of the runs' ratios (three on the M3, six on the EPYC). Of the
264 cells (33 entries, two levels, four configurations) 12 are above 1.05, the gate's margin;
**these are misses of the gate**, listed with the times (ns, the medians over the runs) and the
range of the runs' ratios:

| Machine, compiler | Level | Entry | `hdr` (ns) | `gen` (ns) | Ratio (runs) |
|---|---|---|---|---|---|
| M3, Apple clang 21 | `-O2` | `tp/interval_mul_2` | 1.85 | 1.98 | 1.069 (1.021–1.069) |
| M3, Apple clang 21 | `-O2` | `tp/interval_mul_2rand` | 2.18 | 2.48 | 1.133 (1.091–1.136) |
| M3, Apple clang 21 | `-O3` | `tp/interval_mul_2rand` | 1.89 | 2.10 | 1.108 (1.105–1.162) |
| M3, Apple clang 21 | `-O3` | `tp/make_2` | 0.79 | 0.85 | 1.068 (1.062–1.096) |
| M3, GCC 16 | `-O2` | `tp/from_upward1_2` | 0.42 | 0.43 | 1.108 (0.788–1.235) |
| M3, GCC 16 | `-O3` | `tp/interval_mul_2pos` | 1.47 | 1.70 | 1.158 (1.150–1.159) |
| EPYC, GCC 13 | `-O2` | `tp/add_num_2` | 7.68 | 8.92 | 1.058 (0.943–1.179) |
| EPYC, GCC 13 | `-O2` | `tp/positive_2` | 1.11 | 1.55 | 1.270 (1.242–1.521) |
| EPYC, GCC 13 | `-O3` | `tp/positive_2` | 1.02 | 1.16 | 1.091 (0.982–1.267) |
| EPYC, GCC 13 | `-O2` | `tp/zero_2` | 1.79 | 1.95 | 1.071 (1.022–1.122) |
| EPYC, Clang 18 | `-O2` | `tp/make_2` | 2.54 | 4.35 | 1.678 (1.617–1.787) |
| EPYC, Clang 18 | `-O3` | `tp/make_2` | 2.51 | 2.68 | 1.051 (0.977–1.208) |

The entries `tp/` are loops over independent operands (`interval_mul_2pos` positive operands,
`interval_mul_2rand` products whose signs are random and do not repeat), `sum/` and `prod/` chains;
`tp/interval_mul_2` and `tp/interval_mul_2rand` are the product with its four sign tests printed as
branches (case-split printing), `make_2` the constructor, `positive_2` and `zero_2` predicates. The
largest miss, the constructor with Clang 18 at `-O2` (1.62 to 1.79 in every run), and the others
were not looked into. On the EPYC ten more cells were above 1.05 in one set of three runs and not in
the other: the noise of the loaded machine. The other entries are within 5%, and many faster than
the header (the product `tp/interval_mul_2` takes 0.58 to 0.82 of the header's time on the EPYC,
and 0.79 to 0.82 on the M3 with GCC 16).

**The last comparison (step M8).** Before the experimental two-limb header was removed, the
comparison was run once more on the step's tree (`upward2_compare.py --generated`): 534 409 cases
per compiler and form, Apple clang 21 on an Apple M3 Max (NEON and two numbers), GCC 13 and Clang 18
on an AMD EPYC 7452 (SSE with FMA and two numbers). In every one, no result differed from the
header's off the products' slow path, none by the sign of a zero only and none by the bits of a NaN
only; on the slow path, 31 144 cases (31 193 with GCC 13), all containing the exact range and the
header's result, 5 481 to 5 870 of them with the header's bits. The comparison was then removed
with the header, and not kept against a frozen copy of it: the header is in the repository's
history, its algorithms are the listings' (bit for bit, as above), and the type that replaces it is
tested against the interpreter (`crosscheck.compiled.upward2`) and in exact arithmetic
(`api.upward2.check`), which do not need it.

**The products' slow path** (entries `_slow`: half-lines made of the benchmark's operands, one
bound infinite) is where the generated code differs from the header (decision 9): the one-limb
product on the first limbs where the header computes eight candidate products of two limbs. There
the generated kernels take a sixth to two thirds of the header's time (the ratios at `-O2`, then
`-O3`):

| Entry | M3, Apple clang 21 | M3, GCC 16 | EPYC, GCC 13 | EPYC, Clang 18 |
|---|---|---|---|---|
| `tp/interval_mul_2_slow` | 0.323, 0.318 | 0.331, 0.328 | 0.242, 0.206 | 0.224, 0.289 |
| `tp/mul_sel2_2_slow` | 0.546, 0.547 | 0.603, 0.604 | 0.468, 0.369 | 0.478, 0.595 |
| `tp/sqr_2_slow` | 0.289, 0.287 | 0.320, 0.324 | 0.237, 0.197 | 0.248, 0.321 |
| `tp/mul_num_2_slow` | 0.258, 0.257 | 0.285, 0.315 | 0.234, 0.183 | 0.210, 0.290 |

So the slow path needs no case-split printing to keep the speed: `upward_mul_special_2` is printed
straight, as a cold function.

### The arrays' product after decision 12 (step M7d)

The test of the candidates' heads (decision 12) costs the product on arrays 8% to 14% of its time
on the benchmark's entry `x2a/tp/interval_mul_2` (`bench/x2_arrays.cpp`: four plain arrays of 256
elements each, in L1, operands that never reach the fix-up). Each cell is the ratio new/old of
the medians, over the runs of each program, of each run's minimum time per element; the two
programs differ only in `include/kairn/gen/upward2.hpp` (the listing before and after the
repair) and ran alternately, the order swapped every pair: ten pairs on the Apple M3 Max, with a
load average of about 3; sixteen on the AMD EPYC 7452 (ten for Clang 18 at `-O3`), with a load
average of 48 to 54 on its 128 logical CPUs, each run pinned to the logical CPU that, with its SMT
sibling, was the least busy over the second before (at most 3% busy for the sixteen pairs, 13%
for the ten). The sum and the difference on arrays, whose code did not change, are the control:

| Entry | Level | M3, Apple clang 21 | M3, GCC 16 | EPYC, GCC 13 | EPYC, Clang 18 |
|---|---|---|---|---|---|
| `x2a/tp/interval_mul_2` | `-O2` | 1.132 | 1.123 | 1.131 | 1.092 |
| `x2a/tp/interval_mul_2` | `-O3` | 1.131 | 1.125 | 1.133 | 1.118 |
| `x2a/tp/interval_add_2`, `interval_sub_2` | `-O2` | 1.000, 1.000 | 1.000, 1.000 | 1.054, 1.000 | 0.996, 0.996 |
| `x2a/tp/interval_add_2`, `interval_sub_2` | `-O3` | 1.000, 1.000 | 1.000, 1.000 | 0.999, 1.003 | 0.997, 0.997 |

On the EPYC the control moved by up to 6% between the two builds (the sum with GCC 13 at `-O2`,
in both sets of runs), and other sets of runs gave 1.144, 1.136, 1.082 and 1.077 for the four
cells of the product: there the ratios are good to about 5%. The added work is twelve vector
instructions per two elements in the NEON form (a mask of the magnitude and a comparison for each
of the four heads, four ORs) against some ninety before, and the same count per four elements in
the AVX2 form; the timed operands never take the fix-up, so this is the whole cost. Proposal 12
would halve it.

## The interface

*(Proposed.)* Decisions 6 and 7 took it, and step M8 built it ([As built](#as-built-step-m8)).

- **The types.** `kairn::upward::Interval<double, 2>` and `kairn::upward::Interval<double, 4>`, in
  `<kairn/upward2.hpp>` and `<kairn/upward4.hpp>`, each including `<kairn/upward.hpp>`. The one-limb
  type becomes `template <class T, int K = 1> class Interval`, so that `Interval<double>` keeps its
  meaning; `View<T, K = 1>` likewise. The change of the template's parameters breaks a client's
  forward declaration `template <class T> class Interval;` and a use as a template template
  argument, and changes the mangled names (a header-only library: a rebuild); the alternative,
  separate names (`Interval2`, `Interval4`), avoids that and departs from the default type's
  `Interval<T, k>`. Decision 6 takes the first.
- **`double` only**, as the experimental types: `Interval<float, 2>` is refused by a
  `static_assert` until it is tested; the statements are for every precision, so it would need no
  new proof. *(2026-12-10, version 0.8.0: `Interval<float, 2>` and `Interval<float, 4>` are public,
  with their views and functions on arrays, the same interface as `double`'s. The `float` instances
  needed no new proof: every statement is for every binary format from the kernel's minimum
  precision on (6 and 7 at two limbs; 1, and 4 for the product and the square, at four limbs), all
  below binary32's 24, and the audit applies each theorem to binary32 as to binary64
  (`K_binary32`, `K_binary64`). The generated kernels have their `float` forms, the same listings in
  `float` registers and `fmaf`'s one rounding, tested as those of `double` are (the compiled
  runners in binary32, the self-check, the object-code check).)*
- **The scope** is `kairn::upward::Scope`, as for one limb; MSVC refused, as by the experimental
  headers (rule U6 is kept, so that MSVC could be added later with its own job).
- **The members and functions** are those of the experimental types, with the same names; the
  conversions between the round-up types by explicit constructors, as for one limb.
- **The experimental two-limb header** (`kairn/experimental/upward2.hpp` and its arrays header) is
  removed in the version in which the proved two-limb type lands, with no alias (decision 7): a
  program that includes it moves to `<kairn/upward2.hpp>` and `kairn::upward::Interval<double, 2>`;
  the release notes say so. Four limbs keep the experimental header as it is (with the integer
  cold path) until the four-limb type lands proved; the experiment's forms and studies stay under
  `experiments/`. *(Since, version 0.7.0: the four-limb header and its arrays header are removed in
  the same way, decision 19; the release notes are the entry of 0.7.0 in
  `include/kairn/version.hpp`.)*
- **What stays experimental meanwhile**: four limbs, until the proved four-limb type lands
  ([the generic plan](upward-k.md), which replaced step Q4); the forms; the two-limb
  operations not in the plan (none of the type's are left out). *(Since 0.7.0 the library has no
  experimental header; the forms and studies stay under `experiments/`.)*

### As built (step M8)

`<kairn/upward2.hpp>` holds `kairn::upward::Interval<double, 2>` and `kairn::upward::View<double,
2>` with the functions on arrays, over the kernels of `include/kairn/gen/upward2.hpp` only; the
one-limb type is `Interval<T, K = 1>` and `View<T, K = 1>`; the type is a partial specialization
for `double`, so `Interval<float, 2>` does not compile (where the bullet above has a
`static_assert`; since version 0.8.0 the type is a partial specialization for `float` and
`double`, and only a mix of the two formats is refused); division, the square root, the midpoint, the comparisons and the other operations
with no two-limb kernel fail to compile with a `static_assert` whose message says so; an operation whose kernel is not proved compiles
only with `kairn::unverified` on an operand, as for one limb; `kairn::upward::self_test()` checks
the two-limb kernels too in a file that includes the header. Where it departs from the bullets
above, or adds to them:

- **The functions on arrays** run the kernels' array forms: the sum and the difference give the
  operators' results, bit for bit; the product on arrays is `upward_mul_sel2_2`, the form "sel2"
  of the experimental arrays header, which satisfies the product's statement but may differ in its
  bits from the operator's `upward_mul_2`, as it did in the experimental headers; near $\Omega$,
  where its test fails (decision 12), it gives the operator's result. Since step M7d it is proved,
  and compiles without `kairn::unverified`.
- **MSVC** is refused by the header; **clang-cl**, which defines `_MSC_VER` too, is not refused
  but has never been tested: the CMake tests are registered with GCC- and Clang-style compilers
  only, and no Windows job runs them.
- **The conversion from the default type** checks in a checked build that its operand is a
  canonical `kairn::Interval<double, 2>` with an exact test that runs under the mode upward
  (`canonical_default2`), where the default type's own test would round.
- **The four-limb experimental header** included the two-limb one for its register layer; that
  layer is now in `upward4.hpp` itself, the macro names `KAIRN_UPWARD2_FORM*` kept (they select only
  its registers), and its conversions to and from two limbs go through
  `kairn::upward::Interval<double, 2>`. Its interface does not change.
- **Removed with the header**: `gen/tests/upward2_compare.py` and its program (the last results
  above), `experiments/upward2/`'s project and checks (its README and proof probe stay, as a record),
  and the benchmark's unit of the generated kernels against the header, `bench/x2_gen.cpp`; the
  benchmark's backend `x2` now times the library type. The exact arithmetic of the checks is
  `tests/api/upward2/exact.hpp`.
- **The reference pages** of the two-limb kernels came in step M9: `docs/tools/reference.py` reads
  `gen/claims_upward2.json` beside `gen/claims.json` and prints their pages apart (the class
  `Upward2`; [Two limbs](../../reference/upward.md#two-limbs)), each with its claim, its bound and
  constants, its minimum precision, what its statement assumes of the operations (the `assumes:`
  line of `upward_sqr_2` and `upward_mul_sel2_2`) and its status with the theorem. A claim cites the
  experimental header its algorithm came from, which is no longer in the tree; check 4 of
  `tests/experimental/headers.cmake` takes such a removed path, and the public
  `kairn/upward2.hpp`, out of the text it searches, and still faults any header that
  `include/kairn/experimental/` has, under any of its names, and the namespace.
- **The release notes** are the entry of version 0.6.0 in `include/kairn/version.hpp` (the
  number given in step M9).

**What CUDA would reuse.** The listings and their theorems are about scalar operations and selects,
so a printer for CUDA's `__dadd_ru`, `__dmul_ru`, `__fma_ru` (rounding in the instruction, no mode
to set) would reuse the IR, the statements and the proofs unchanged; the bit tests would become
comparisons, and the case-split printing would not apply (a warp prefers selects). Nothing here
designs that work.

## Work breakdown

Steps sized for one agent each; inputs, what it delivers, its gate, what may run beside it, an
estimate in agent sessions (one agent's run from brief to landed branch; a guess, not a measurement),
and the risk.

| Step | Inputs | Delivers | Gate | After / beside | Estimate | Risk |
|---|---|---|---|---|---|---|
| **M0. Rulings** | this page | the open questions answered; the decisions log | none | none | below 1 | none |
| **M1. Library operations** (done) | this page | `IeeeUpwardOperations.v`, `IeeeUpwardMax.v`: `sub_ru`, `fma_ru`, `fms_ru`, `min_nl_ok` and its two instances, `sign_ok`, `same_ok` and their instances for x86 and arm64; the upward chain lemma | `make -C proofs` green, the audit's axioms unchanged, the one-limb statements unchanged | M0; beside M2, M3 | 1 | low |
| **M2. Real model in the library** (done) | the probes | the probes moved to `proofs/theories/Upward2Real*.v`, built by the CI, with the square, the product by a number and the width added in the real model | the probes' theorems unchanged in statement; built in CI | M0; beside M1, M3 | 2 | low (square: medium) |
| **M3. The bridge** (done) | `IeeeBridge.v`, this page | `IeeeBridgeUp.v`: one direction, the operations of U1′, selects and comparisons; tests on two small listings | proved, audited | M0; beside M1, M2 | 2 | medium: the first bridge with selects and minima |
| **M4. Generator: IR, rules, interpreter, Rocq printer** (done) | M0 | the operations and constant of U1′ in `ir.py`, `rules.py`, `interp.py` (rounding upward in the emulated formats), `rocq.py`; the 21 listings in `gen/kernels/upward_*_2.kernel`; claims in the default two-limb kernels' form (`tight=outward;rel=…;abs=…`), which the oracle reads | the generator's suite; existing generated files byte for byte unchanged; the interpreter on precisions 3 to 8 judged by the oracle with no violation | M0; beside M1 to M3 | 2 | medium: the product's listing |
| **M4b. The products' slow path** (done) | M4, decision 9 | `upward_mul_special_2` as the one-limb product on the first limbs, its claim `tight=none`; the interpreter, the oracle and the generated statements; a count of the cases inside the products' hypothesis that reach it; the comparison with the experimental header by containment there | as M4, and the comparison with the header | M4; beside M5, M6 | 1 | low |
| **M5. Generator: C++ printers** (done; the times' misses in [Measured](#measured-step-m5)) | M4 | the printers' additions (the table, fused tests, case-split printing, cold functions, the barriers of U8); `include/kairn/gen/upward2.hpp` | the compiled runners bit for bit the interpreter's in every form; bit for bit the experimental header on its checks but for the products' slow path (containment, decision 9); the object-code counts | M4 | 2 | medium: case-split printing is new |
| **M6. Proofs: sums, conversions, predicates** (done, in two parts: M6a the sum family, M6b the others) | M1 to M4 | the theorems of every two-limb kernel but the products: 16 of the 21 | `ieee_status: proved`, the audit | M1–M4; beside M7 | 2 | low |
| **M8. Library and tests** (done: [As built](#as-built-step-m8); the times are step M9's benchmarks) | M5 | `<kairn/upward2.hpp>`, the template change of the one-limb type, the experimental two-limb header removed, the tests (the experiment's checks as ctest), the CI | every workflow green; the gate's times on the two machines | M5 (and M6, M7 before landing) | 2 | low |
| **M7. Proofs: products** (done; `upward_mul_sel2_2` after the repair of its listing, decision 12, in step M7d) | M1 to M4, M4b (decision 9), M6's shared lemmas | the theorems of `upward_mul_2`, `upward_mul_special_2` (the one-limb theorem on the first limbs; its first lemma, the model's conversion, is in `IeeeUpward2MulSpecial.v`), `upward_mul_sel2_2`, `upward_mul_num_2`, `upward_sqr_2`, the four callers with [their fast paths](#new-lemmas-by-family) | as M6 | M1–M4, M4b, M6 | 2 | low to medium: the fast-path lemmas |
| **M9. Documentation and benchmarks** (done: the reference pages in [As built](#as-built-step-m8); the times in [the measurements](../results/bench-upward.md#two-limbs); version 0.6.0) | M8 | the concept and reference pages, the README's milestone list, the decisions log, the version; the benchmarks redone | `mkdocs build --strict`, the reference check | M8 | 1 | low |
| **Q0. Four-limb feasibility probe** (replaced: the probe of a generic number of limbs, `experiments/upward-k/`, and [the generic plan](upward-k.md#work-breakdown), decision 14) | M1, M3, M6 | in `experiments/upward4/proofs/`: the real-model upward chain of `qadd_accurate` and `qmul`, the "later limbs $\le 0$" lemma, `qmax`'s order lemma, and the IEEE theorem of one four-limb kernel (the sum with F-A) through the bridge; F-A in the experimental header behind a macro with its times on the two machines | the theorem proved and audited; the time to check it; F-A's times; a go or no-go for Q1 to Q4 with the reasons | M6 | 3 | medium: the size of the listings |

Then, in outline, if Q0 says go: **Q1** the four-limb listings and printers (the network kernels and
F-A, the integer cold path removed); **Q2** the sums' and width's soundness proofs; **Q3** the
products' and square's; **Q4** the library type, tests, benchmarks and documentation, the experimental
header removed. The four-limb width bound, and the refinements F-C if clients need them, come
after. **This outline is replaced** by [the generic plan's work breakdown](upward-k.md#work-breakdown)
(decision 14).

**Parallel work.** M1, M2, M3, M4 at once; then M5 beside M6 and M7; then M8, M9. Q0 can start once
M6 has shown the bridge on real kernels.

**The largest risks**, in order:

1. **The four-limb listings' size** in the proof assistant (Q0 measures it).
2. **Case-split printing** (M5): new in the printers, which are trusted; mitigated by the bit-for-bit
   comparison with the interpreter and with the experimental header.
3. **Speed**: the generated `min_nl`/`max_nl` (`FMINNM`, `FMAXNM` on arm64) and the selects in place of
   the header's shuffles could cost more than 5%; the gate says so before landing.
4. **The products' fast-path lemmas** (M7): that inside the hypothesis of I4′ no product reaches
   its slow path, argued from precision 4 on and tested; proved from precision 7 for the product,
   the square and the product by a number. The slow path itself, once the eight candidates'
   special cases, is the one-limb theorem (decision 9). The arrays' product's statement was false
   near $\Omega$ by a fault of its listing (open question 7); the listing was repaired (decision
   12) and proved.

## Open questions

The five questions of the first draft and what became of them:

1. **The four-limb fallback**: F-A (decision 5); F-B and building F-C now were the alternatives.
2. **The four-limb tightness tests**: removed (decision 5, which chose F-A as described, without
   them); keeping them only to choose between the fast result and the fallback was the alternative.
3. **The names**: `kairn::upward::Interval<double, 2>` and `<double, 4>` (decision 6); new names
   such as `Interval2` were the alternative.
4. **Sharper constants** for the two-limb width bounds ($64u^2$, $40u^2$, about 10 and 2.5 times
   what was measured): not in the first delivery *(proposed, still open)*: the difference is far
   below anything measured to matter, and a later step can tighten them without changing the code.
5. **The experimental two-limb header**: removed at once (decision 7); an alias for one version was
   the alternative.

A question the generator's work raised, settled by step M6b:

6. **What `upward_from_interval_2` claims.** The kernels table and the statements describe its
   result (the upper pair of each bound, its head rounded outward and the rest rounded
   outward), which is what its listing computes; it is not exact, since the rest is not always a
   number. Both are now proved ([Statements](#statements)): the claim of its
   description, made stronger, `encloses_interval` with I1 to I3, I5′ and, for bounds of the
   exact range at most $2^{e_{\max}-1}$ in magnitude, each bound of the result within
   $4u^2\lvert v\rvert$ of the exact one, for every precision (minimum 1), in place of the
   proposed $8u^2\lvert v\rvert + \eta$; and the description, the least upper pair at or above
   each bound wherever its head is below $\Omega$ in magnitude, as a theorem beside the generated
   statement (`upward_from_interval_2_pairs`). The constant $4u^2$ is needed only at precision 1,
   where a head $\Omega$ can occur under the threshold: there the bound $2^{e_{\max}-2} +
   2^{e_{\min}}$ becomes $\Omega = 2^{e_{\max}-1}$, an excess whose ratio to $\lvert v\rvert$ tends
   to $1 = 4u^2$ as $e_{\max}$ grows. From precision 2 the proof's lemmas give $2u^2$, which
   binary64 nearly reaches with the bound $1 + 2^{-1074}$ (these two examples are computed by
   hand, not proved).

A question step M7 raised, settled by decision 12 and step M7d:

7. **The arrays' product near $\Omega$.** The statement of `upward_mul_sel2_2` was false, also
   with `same_refl_ok` (decision 11), by a fault of its listing: the refutation
   `upward_mul_sel2_2_spec_false` (`proofs/theories/IeeeUpward2Sel2False.v`, by computation,
   audited) was dropped when the listing was repaired, and its counterexample is this. In
   precision 7 with $e_{\max} = 8$ ($\Omega = 254$, $\mathrm{pred}(\Omega) = 252$), with
   `max_sel`, `le0_cmp`, `lt0_cmp`, `same_cmp` (each with its properties) and one NaN for every
   operation: $x = [14335/512, 28]$ ($x_{uh} = 28$, $x_{nh} = -111/4$, $x_{nl} = -127/512$) and
   $y = [9215/1024, 9]$ ($y_{uh} = 9$, $y_{nh} = -71/8$, $y_{nl} = -127/1024$), the other second
   limbs $+0$. Both are positive, so the listing's default candidate for the upper bound is
   $x_n \cdot y_n$, a lane of two upper pairs with negative heads, which the lane lemma of
   `upward_mul_2` does not cover (its two kinds: both heads $\ge 0$, or a head $\le 0$ times the
   negation of an upper pair). Its exact value $(x_{nh} + x_{nl})(y_{nh} + y_{nl}) \approx 251.96$
   is below the true upper bound $28 \cdot 9 = 252$, but the lane's leading product is
   $\mathrm{RU}(x_{nh} y_{nh}) = 248$ and its correction rounded upward is $4.0625$, so the head
   is $\mathrm{RU}(252.0625) = 254 = \Omega$ with the second limb $-31/16$. Every leading
   product passed the old test (at most 252), the `lexmax` with the other candidate
   $x_u \cdot y_u = (252, 0)$ took this pair, and a head $\Omega$ with a nonzero second limb is
   not an upper pair: the result was not canonical, I1 failed (its value $254 - 31/16$ still
   contained the range). The interpreter gave the same result in every machine form (`--max sel`
   or `nm`, `--sign cmp`, `bits+` or `bits-`, `--same cmp` or `bits`), on the format
   `fp:7:-12:1`, Flocq's with $p = 7$ and $e_{\max} = 8$. The fault was the listing's
   (transcribed from the experimental header's `mul_pack`, form `sel2`), not the model's
   generality. With the repair the head $\Omega$ fails the new test, and the element's result
   is `upward_mul_2`'s, $[251.875, 252]$ (the upper pair $(252, +0)$, the lower $(-250, -15/8)$),
   which contains the exact range $[132097025/524288, 252]$, $132097025/524288 \approx 251.96$; a
   regression test in the generator's suite checks it in every machine form
   (`Oracle.test_the_arrays_product_near_omega`).

   **Binary64 operands reach it** (step M7d's search, on an AMD EPYC 7452 with GCC 13, the
   kernels' AVX2 and SSE2 forms). The fault needs a candidate whose two heads are negative, with
   negative second limbs, and whose exact product is below $\mathrm{pred}(\Omega)$ by about
   $2^{-104}$ of it or less: in practice two narrow intervals at heads whose product is
   $\mathrm{pred}(\Omega)$, or nearly. In $10^8$ samples, nine in ten drawn that way (heads whose
   exact product is $\mathrm{pred}(\Omega)$ or below it by fewer than 64 units of $2^{918}$ or
   $2^{919}$, found by factoring, the exponents split at random; intervals from a point to a width
   of $2^{-8}$ of their heads' unit in the last place; every sign) and one in ten with random
   heads whose product is the greatest double at most $\mathrm{pred}(\Omega)$, the old listing
   returned 766 662 results that are not canonical (a head $\pm\Omega$ with a nonzero second
   limb), the same in both forms, and so did the experimental two-limb functions on arrays of
   version 0.5.0; the repaired listing
   returned none, and its results there are the scalar product's. One such pair of operands:
   $x$ with $(u_h, u_l) = (-\mathtt{0x1.a7f2bffffffffp{+}52}, -\mathtt{0x1.fffffffffffffp{-}1})$
   and $(n_h, n_l) = (\mathtt{0x1.a7f2cp{+}52}, 0)$, $y$ with
   $(u_h, u_l) = (-\mathtt{0x1.352b790e7ffffp{+}971}, -\mathtt{0x1.fffffffffffffp{+}918})$ and
   $(n_h, n_l) = (\mathtt{0x1.352b790e8p{+}971}, 0)$: two intervals of width $2^{-53}$ and
   $2^{866}$ at negative doubles whose product is $\mathrm{pred}(\Omega)$; the old upper pair of
   the result was $(\Omega, -\mathtt{0x1.ffffffffffffcp{+}970})$. In $10^8$ samples of the
   second kind only, none: data whose products come near $\Omega$ by chance does not reach it,
   data built from such factors does. The four-limb experimental functions on arrays compute each
   element by the case table of the four-limb product, not by `sel2`: on the same $10^8$ samples
   every result equalled the four-limb operator's, and none had a head $\pm\Omega$ with a nonzero
   rest. `api.upward2.check` now runs near-$\Omega$ operands of this kind (`run_near_omega`) and
   requires the arrays' product to give the operator's result wherever a head is $\pm\Omega$.

## References

- [BGM17](phase0/references.md#bgm17), [JMP17](phase0/references.md#jmp17),
  [MR22](phase0/references.md#mr22) (MIT), [ORO05](phase0/references.md#oro05),
  [JMMP16](phase0/references.md#jmmp16), [QD](phase0/references.md#qd) (BSD-3-Clause, no code taken),
  [ExpFloat](phase0/references.md#expfloat) (MIT), Flocq
  ([references](phase0/references.md#proof-assistants), LGPL v3 or later, a build-time dependency of
  the proofs).
- S. Boldo, S. Graillat, J.-M. Muller, as quoted by Yang et al., *On the robustness of
  double-word addition algorithms*, [arXiv:2404.05948](https://arxiv.org/abs/2404.05948), Lemma 3.7:
  the error of a sum rounded up is a number when the exponents differ by at most $p - 1$.
- Flocq 4.2.2, the source read for this page: `IEEE754/Binary.v` (`Bplus_correct`,
  `Bminus_correct`, `Bmult_correct`, `Bfma`, `Bfma_correct`, `binary_overflow`, `Bcompare_correct`,
  `Bsucc_correct`, `Bpred_correct`) and `IEEE754/BinarySingleNaN.v` (`Bfma_correct`,
  `Beqb_correct`, `Bltb_correct`, `Bleb_correct`); no minimum or maximum is defined.
- [Intel SDM](upward.md#intel-sdm): `MINPD`, `MAXPD`, `VFMADD…PD`, `VFMSUB…PD`;
  [Arm ARM](upward.md#arm-arm): `FMINNM`, `FMAXNM` and their pseudocode `FPMinNum`, `FPMaxNum`;
  `FMLA`, `FMIN`, `FMAX`.
- The experiment READMEs: `experiments/upward2/README.md` and `experiments/upward4/README.md`,
  whose measurements this page quotes.
