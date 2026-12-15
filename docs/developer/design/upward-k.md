# Four limbs rounded upward, proved for every number of limbs: design

This page is the plan for the round-up interval of four limbs, `kairn::upward::Interval<double, 4>`,
proved by theorems written **once for every number of limbs $k$** and instantiated at $k = 4$. It
follows [Two and four limbs rounded upward](upward-multi.md), whose two-limb part is built (version
0.6.0, 21 kernels proved) and whose four-limb outline (steps Q0 to Q4 and the sections on four limbs)
it replaces (decision 14). It rests on a feasibility probe, `experiments/upward-k/` (its
[README](https://github.com/danielepanozzo/kairn/blob/main/experiments/upward-k/README.md), cited below
as "the probe"), which wrote the sum generically, proved its soundness for every $k$ in Rocq, and
measured everything else. Notation is that of [Numbers](phase0/numbers.md): $p$ the precision, $u =
2^{-p}$, $\eta$ the smallest positive subnormal number, $\Omega$ the greatest finite number,
$\mathrm{RU}$ rounding toward $+\infty$; $v$ is a bound of the exact range of an operation.

**State on 2026-12-10, version 0.7.0.** Stage 1 is built and proved (steps G1 to G7):
`kairn::upward::Interval<double, 4>` in `kairn/upward4.hpp`, over 21 kernels generated from the
listings that `gen/kairn_gen/upward_k.py` writes, **all 21 proved** in the IEEE model on all values
(`upward_mul_4` and `upward_sqr_4` from precision 4, decision 22; the
[proofs page](../../proofs/index.md)), with its tests, its reference pages, its concept section
([Four limbs](../../concepts/upward.md#four-limbs)) and the speed gate's measurements
([Four limbs](../results/bench-upward.md#four-limbs)); the experimental four-limb header is removed
(decision 19). Of stage 2, in the real model only: L-passes is proved for the sum
([The fallback](#the-fallback)), and so is the sum's width bound in the mixed form of decision 21,
for every $k \ge 3$ (step W2, `UpwardKRealSumExcess.v`), and the product's width bound at three and
four limbs, under a condition on the operands' limbs (step W3, decisions 23 and 24,
`UpwardKRealMulExcessLimbs.v`); none is carried to the IEEE statements, which claim no width. The
stage-2 statements (W4) are not done. Two claims of stage 2 as this page first wrote them are false:
the sum's relative to the result, and the product's relative to the result, which fails not only
near underflow but at results of ordinary size, and for the generic product from six limbs on
([Stage 2](#stage-2-the-width-bound)). The probe's README has the measurements behind this page
(sections 13 to 17). This page was written before the work; where a later step changed or refuted
it, the section says so, dated. *(Step G7a, 2026-12-11.)* Seven kernels of $k$ limbs, printed from
one description for every $k$, are proved in the IEEE model for every $k$ (the products under a
condition on the precision), and audited with the library's proofs
([Every number of limbs](#every-number-of-limbs)).

**Since 2026-12-10: any number of limbs.** By the owner's decisions 25 to 28, the round-up interval
is built for any number of limbs: `kairn::upward::Interval<T, K>` in `kairn/upward_k.hpp`, for every
`K >= 2` at compile time, over those kernels of $k$ limbs, printed in C++ from the description their
Rocq model is printed from (step G5, [Any number of limbs](#any-number-of-limbs)). Two and four
limbs keep the types and kernels above.

**Stage S1 (2026-12-14): the exact operations.** By the owner's decision of 2026-12-14 (the list of
operations on every Kairn type), the four-limb type has six kernels more, `upward_abs_4`,
`upward_min_4`, `upward_max_4`, `upward_rel_less_4`, `upward_rel_strict_less_4` and
`upward_common_4`, written by `gen/kairn_gen/upward_k.py` from functions of $k$ and proved in the
IEEE model on all values, every precision, in `IeeeUpward4Order.v` (27 kernels in all);
[The exact operations of stage S1](#the-exact-operations-of-stage-s1). The type of any number of
limbs does not have them: [below](#the-exact-operations-of-stage-s1).

**What is decided, and by whom.** The owner's decisions are those numbered 1 to 28 in
[Decisions](upward-multi.md#decisions) of the two-limb page; the three of 2026-12-09 that shape this
page, the four of the same date that answer its open questions (16 to 19), the five of 2026-12-09
and 2026-12-10 taken during the work (20 to 24), and the four of 2026-12-10 on any number of limbs
(25 to 28) are repeated [below](#decisions). The page's three
other open questions were not put to the owner: the steps settled them as the page recommended
([below](#decisions)), and the steps chose the route of the stage-1 proofs, which the owner was told
of and may reverse ([below](#decisions)). Everything else here is a proposal, marked
*(proposed)* where it is made and listed in [Proposals](#proposals); the
[Open questions](#open-questions) are kept with their options, each with its answer.

**How to read this page without a background in proofs.** A *network* is a fixed sequence of
floating-point operations, the same for every input (no loops, no tests but selects); the library's
C++ runs it, and its Rocq model is a function that performs the same operations on real numbers.
*Generic in $k$* means one definition and one theorem that hold for a list of limbs of any length;
*instantiated at 4* means using that theorem for lists of length 4. *Soundness* is what an interval
must never get wrong: the result contains every possible exact answer and is a valid state. The
*width bound* is a quality claim: how far beyond the exact answer the result may be. Soundness is
proved first; the width bound is a later stage (decision 2).

## In short

- **One network per operation, for every $k$.** The sum `add_k` and the product `mul_k` are
  written once as functions of $k$ (the probe's, the product repaired as below). At $k = 2$ the
  product has the shipped `pair_mul`'s operations and values, and the sum with one level fewer gathered exactly is the
  shipped `add_r`, operation for operation; at $k = 4$ they have 127 and 111 operations
  per lane, against 118 and 108 for the experimental header's hand-written networks.
- **The product's accuracy gap is found and repaired.** The probe's generic product was up to 1.8
  times less accurate than the experimental `qmul` ($67$ against $38\,u^4|v|$ exhaustively at $p =
  3$). The cause is the order in which the levels of partial products are summed: the probe summed
  the terms that are at most zero first and the positive ones last, so its partial sums grew to the
  size of the terms that later cancel, and their rounding errors, carried down, were large. Summing
  each level's products first and its errors apart (as `qmul` does), and the last level with its
  chain of products first, gives `qmul`'s accuracy or better: $35.6$ exhaustively at $p = 3$, and
  $38.7$ (first lane) in binary64 as `qmul`, for one operation more than the probe's product at
  $k = 4$ ([The product's accuracy](#the-products-accuracy)).
- **The invariant needs a test from $k = 3$, and a fallback.** The last pair of limbs is canonical
  by construction; the others are tested ($k - 2$ comparisons per lane). Where the test fails, the
  fallback renormalizes up to $N_k$ times and, if that is still not canonical, normalizes to two
  limbs, which is canonical by construction. **Soundness holds for any $N_k$** (machine-checked in
  the probe). $N_k = k - 2$ always sufficed in measurement, exhaustively at $k = 3$ to 5 and on half the pairs at $k = 6$; that it
  always suffices for the sum is now proved, for every $k \ge 3$ from precision 4 with $2k + 1 \le
  2^p$ (`UpwardKRealPassesNet.v`), and the width bound needs it ([The invariant](#the-invariant-its-test-and-its-fallback)).
  At $k = 4$ that is two passes (decision 16, which replaces decision 5's one).
- **Claims.** Stage 1, for every kernel at $k = 4$: a canonical result, empty exactly when an
  operand is, containing the exact range, bounded only when the range is within $\Omega$, for every
  precision (the product of two intervals and the square from precision 4, decision 22: they are false at precision
  1, [The minimum precision of the products](#the-minimum-precision-of-the-products)), on all values (special
  values and overflow included); built and proved. Stage 2, the width bound, as first written here
  (each bound within $A_4 u^4|v| + B_4\eta$ of the exact one) is **false** for the sum relative to
  the result, as soon as the operands cancel by more than their first limb, and for the product
  where the products of the operands' tails underflow, even at results of ordinary size. The sum's
  claim is now the mixed bound $D_k(u^k|v| + u^{k+1}(|x| + |y|))$ (decision 21), proved in the real
  model for every $k \ge 3$ ($D_4 = 66176$); the product's is $A_ku^k|v|$ under a condition on the
  operands' limbs (decisions 23 and 24), proved in the real model at $k = 3$ and 4 from precision 7
  ($A_3 = 768$, $A_4 = 10752$) and false for the generic product from $k = 6$; $k = 5$ is neither
  proved nor refuted ([Claims](#claims)).
- **The proofs.** The real-model theorems are generic (definitions over lists, induction on the
  levels and passes); the IEEE layer (special values, overflow, the bridge to the generated code) is
  per size, as decision 14 says. The link of each four-limb listing to the generic definition by
  computation, which this page planned, is infeasible at $k = 4$: the generated model with every
  `let` inlined has $10^{14}$ to $10^{15}$ nodes. The model is printed with `ulet` and walked one
  statement at a time, and the stage-1 theorems are proved by a direct argument on the listings in
  the IEEE model, the links of a lane of the sum and of the product to the generic networks kept as
  audited theorems (chosen by the steps; the owner was informed on 2026-12-09 and may reverse it)
  ([The generator and the proofs](#the-generator-and-the-proofs)).
- **The generator** gains a module that traces the generic networks into ordinary straight-line
  listings (`gen/kernels/upward_*_4.kernel`, committed and checked for freshness); the IR, the
  rules, the printers and the bridge need nothing new for four limbs but the size.
- **C++.** Operators keep one register of two lanes per limb, $(u_i, n_i)$, as the two-limb type
  and the experimental header do; the functions on arrays use the packed printers (four elements per
  AVX2 register). Rule U4′ applies as decided (decision 13). The speed gate timed the type against
  the experimental header in the same run before the header was removed: 67 of 102 cells missed the
  gate's 5%, the square the most, 1.64 to 2.09 times the header's square
  ([The speed gate](#the-speed-gate-and-the-experimental-header-meanwhile)).
- **The work**: about 17 agent-days for soundness at $k = 4$ (seven steps, at most four agents at
  once) and 13 to 20 more for the width bound, the largest risk, with a per-size fallback and a
  trigger for taking it ([Work breakdown](#work-breakdown)). Stage 1 is done; of stage 2, L-passes,
  the sum's width bound and the product's at three and four limbs, in the real model.

## Decisions

The owner's decisions of 2026-12-09, numbered after the twelve of
[the two-limb page](upward-multi.md#decisions), where they are recorded too:

13. **Rule U4′ is confirmed and kept** ([The rules](upward-multi.md#the-rules)): no barrier in a
    kernel that only moves, compares and selects, nor on the outputs of `upward_make_2`. The speed
    cells over 5% against the removed experimental two-limb header
    ([Measured](upward-multi.md#measured-step-m5)) and the 8% to 14% cost of the repaired arrays'
    product ([decision 12](upward-multi.md#decisions)) are accepted.
14. **The four-limb round-up interval is done by generic theorems**: the networks written and their
    real-model theorems proved once for every number of limbs $k$, instantiated at $k = 4$; the IEEE
    layer (special values, overflow, the bridge) per size. This page is that plan; it replaces the
    four-limb outline of the two-limb page (Q0 to Q4).
15. **A round-up ball is wanted at two limbs only**: `Ball<double, 2>` of the round-up family, not at
    other sizes. That ball has its own design; nothing on this page depends on it, and this page plans
    no ball (the probe's generic ball and its negation network are not needed).

The owner's decisions of 2026-12-09 on this page's [open questions](#open-questions), numbered after
those, and recorded in [the two-limb page](upward-multi.md#decisions) too:

16. **The fallback renormalizes $k - 2$ times, two passes at four limbs**, then normalizes to two
    limbs, replacing the one pass of decision 5 (open question 1).
17. **No special array-product kernel at four limbs**: the functions on arrays use the operator's
    product kernel element by element (open question 6).
18. **The width bound's proved constants may be the generic proof's**, with no sharper constants
    proved for four limbs only (open question 7).
19. **The experimental four-limb headers are removed, with no alias, in the version that lands the
    proved `Interval<double, 4>`** (open question 4).

The owner's decisions of 2026-12-09 and 2026-12-10 taken during the work, recorded in
[the two-limb page](upward-multi.md#decisions) too (22 asked by step G5b):

20. **The round-up ball is not built now** (2026-12-09). Decision 15 wants it at two limbs only; it
    waits.
21. **The width claim of the four-limb sum is the mixed bound** (2026-12-09): each bound's excess
    over the exact bound $v$ at most $D(u^k\lvert v\rvert + u^{k+1}(\lvert x\rvert + \lvert
    y\rvert))$, $\lvert x\rvert$ and $\lvert y\rvert$ the magnitudes of the operands, in place of a
    bound relative to the result alone, which is false after a cancellation
    ([Stage 2](#stage-2-the-width-bound)). Step W2 proved it in the real model for every $k \ge 3$,
    with no term in $\eta$ (`gadd_excess_mixed`, $D_4 = 66176$); it is not carried to the IEEE
    statements yet.
22. **A minimum precision is accepted for the three four-limb product kernels** (2026-12-09) `upward_mul_4`,
    `upward_mul_num_4` and `upward_sqr_4`, at most 24, on the ground that only binary32 and binary64
    are to be used. The owner approved the limit, not a number: the minimum $p_0$ is chosen by the
    step that proves them, as its proof needs, and set as `min_precision` in their descriptions.
    Their slow path `upward_mul_special_4` keeps every precision. The tests below $p_0$ keep running
    through the oracle (measured, not claimed). Why it was asked: on the fast path the IEEE run is the
    real model's only while no value of the network reaches $2^{e_{\max}}$, and the lemma of
    magnitudes that shows it at two limbs holds from precision 7; at four limbs no argument was found
    that holds at every precision, though no case was found where a value leaves the range (every
    case of two small formats of precision 1 and 2, and samples near overflow at precisions 1 to 7).
    Step G5b chose 4 for `upward_mul_4` and `upward_sqr_4`, which are false at precision 1, and none
    for `upward_mul_num_4`.
23. **The width claim of the four-limb product is $A u^4\lvert v\rvert$ under a condition, with
    containment only outside it** (2026-12-10); no change to the code. The claim relative to the
    result is false for some operands ([Stage 2](#stage-2-the-width-bound)). As decided, the
    condition was a threshold on the size of the result, fixed by the proof; decision 24 replaces
    that form.
24. **The product's condition is stated on the operands' limbs, not as a threshold on the size of
    the result** (2026-12-10). It replaces the form of decision 23, after the proof showed that the
    threshold announced earlier, near underflow, was wrong: an operand with a limb of the size of
    $\eta$ can break the bound at results of ordinary size (about 0.77 in binary64), so that a threshold
    on the result would be 64 at three limbs and 1024 at four. The condition: the heads' product
    $\lvert a_0b_0\rvert \ge \eta/\rho^{k+1}$, $\rho = 2u$ ($2^{-866}$ and $2^{-814}$ in binary64),
    and, when both second limbs are nonzero with a positive product,
    $\lvert a_0b_1\rvert + \lvert a_1b_0\rvert \ge 16\eta$ at three limbs, $64\eta$ at four. Step W3
    proved under it, in the real model, $0 \le E \le 768u^3\lvert v\rvert$ and
    $10752u^4\lvert v\rvert$ from precision 7, at every size of the result
    (`mul3_limbs`, `mul4_limbs`); it is not carried to the IEEE statements yet.

The owner's decisions of 2026-12-10 on the round-up interval of any number of limbs
([Any number of limbs](#any-number-of-limbs)), recorded in [the two-limb page](upward-multi.md#decisions)
too:

25. **Proved for every $k$, the code generated from the same description, nothing unproved
    shipped** (2026-12-10): the kernels of $k$ limbs are printed, as C++ and as the Rocq model the
    proofs are about, from one description written once for every $k$
    (`gen/kairn_gen/upward_generic.desc`), and their theorems are proved once for every $k$; no
    operation of the type compiles without the marker `kairn::unverified` unless its kernel is proved
    at that $k$ and precision.
26. **`Interval<T, K>` for any $K \ge 2$, chosen at compile time** (2026-12-10): `K = 2` and `K = 4`
    keep their proved kernels and their types unchanged (`kairn/upward2.hpp`, `kairn/upward4.hpp`);
    every other $K \ge 3$ runs the generic code.
27. **Containment only for the generic product, no width claim** (2026-12-10): the product of two
    intervals, the product by a number and the square of the generic kernels claim a canonical
    result that contains the exact range, and nothing of its width (the generic product has no bound
    of the form of decision 23 from six limbs on: [Stage 2](#stage-2-the-width-bound)).
28. **The first version** (2026-12-10): the sum, the difference, the product and the square of two
    intervals, the operations with a number, the functions on arrays, for `float` and `double`.

The owner's decision of 2026-12-11, in the question dialog, after the work of step G5 (recorded in
[the two-limb page](upward-multi.md#decisions) too):

29. **The default cap on `K` is 8** (2026-12-11): `KAIRN_UPWARD_MAX_LIMBS` is 8 unless a program
    defines it larger, the same in every file; a `K` above it is refused at compile time with a
    message ([The cap on `K`](#the-cap-on-k)). The work had proposed 16.

Chosen by the steps, as this page recommended, **not decided by the owner** (2026-12-09): the
products' slow path at four limbs is the one-limb product on the first limbs padded with zeros, as
decision 9 at two limbs (open question 2); step W1 starts beside stage 1 as a probe and lands nothing
before stage 1 (open question 3); the speed gate is 5% per entry against the experimental header,
the misses reported (open question 5).

Chosen by the steps, **not decided by the owner; the owner was informed on 2026-12-09 and may reverse
it**: the stage-1 theorems of the sums and of the products are proved by a direct argument on the
listings in the IEEE model, not through the bridge and the generic real-model theorems that decision
14 names ([The sums](#the-sums-a-direct-argument-on-all-values),
[The products](#the-products-the-sums-direct-argument)); the links of a lane of the generated sum
and product to the generic networks (`IeeeUpward4Glue.add4_lane`, `IeeeUpward4MulGlue.mul4_lane`)
are kept as audited theorems; and the generated model is printed with `ulet`
([Linking each size](#linking-each-size-to-the-generic-definitions)).

Decisions 2 (four limbs: soundness first, the width bound later), 3 and 5 (the integer cold path
replaced by "keep and normalize", the tightness tests removed; the one pass of 5 replaced by 16), 6
(the name `Interval<double, 4>`) and 9 (the products' slow path is the one-limb product on the first
limbs, for two limbs) bear on this page as well; where it extends or departs from one, it says so.

## Proposals

Each is made where the page says so; listed here for review. Those that an answer to an
[open question](#open-questions) settled say so.

1. The generic networks `add_k` (with $m = k - 1$) and the repaired `mul_k` as the four-limb
   type's sum and product ([The networks](#the-networks)).
2. The invariant's test on every pair but the last, and the fallback "up to $N_k$ renormalization
   passes, then the two-limb normalization", with $N_4 = 2$ ([The invariant](#the-invariant-its-test-and-its-fallback);
   $N_k = k - 2$ is decision 16).
3. The vocabulary of states over lists of limbs, written once for every $k$
   ([Values](#values)).
4. The claims in two stages, with the precision hypothesis of stage 2 on its width bound only, so
   that the soundness conjuncts keep holding for every precision ([Claims](#claims)).
5. The generator's module that expands the generic networks into committed four-limb listings
   ([The generator and the proofs](#the-generator-and-the-proofs)).
6. The link of each four-limb listing to the generic definition by computation; `add_k_prog` only
   when a size above four is wanted. *(Not done: infeasible at $k = 4$; the steps proved stage 1
   directly, [Linking each size](#linking-each-size-to-the-generic-definitions).)*
7. The products' slow path at four limbs: the one-limb product on the first limbs, padded with three
   zeros, decision 9 carried to four limbs ([The IEEE layer](#the-ieee-layer-at-four-limbs); chosen by
   the steps as recommended, open question 2).
8. The square as `mul_k` of the larger bound by itself, as at two limbs, with no network of its own
   in the first delivery; the arrays' product element by element through the operator's kernel, with
   no `sel2` form ([The other kernels](#the-other-kernels); the arrays' part is decision 17). The
   square is the speed gate's largest miss ([The speed gate](#the-speed-gate-and-the-experimental-header-meanwhile)).
9. Registers of two lanes per limb for the operators, the packed printers for arrays; no form that
   puts the limbs of one bound across the lanes of a register ([C++](#c)).
10. The speed gate: the generated kernels within 5% of the experimental header per entry of the
    benchmark, misses reported ([C++](#c); chosen by the steps as recommended, open question 5).
11. The experimental four-limb header removed, with its arrays header, when the proved type lands,
    with no alias (decision 19).
12. The width-bound work started as a probe beside stage 1, without landing before it
    ([Work breakdown](#work-breakdown); chosen by the steps as recommended, open question 3).

## Values

An **upper expansion** of $k$ limbs is a list $z_0, \ldots, z_{k-1}$ of numbers of the format with
$z_i = \mathrm{RU}(z_i + z_{i+1})$ for every adjacent pair: the two-limb "upper pair" invariant
([Values](upward-multi.md#values)), pair by pair. Its value is the exact sum of its limbs. The probe
proved, for every length (`rocq/UpkInvariant.v`, machine-checked in the real model):

- the pairwise invariant is equivalent to the strong one, $z_i = \mathrm{RU}(z_i + z_{i+1} + \cdots
  + z_{k-1})$ for every $i$ (`canonical_strong`); so the head is the value rounded up
  (`head_round`) and has the value's sign (`head_nonpos_iff`), and every later limb is at most zero;
- one list per value (`canonical_unique`), and the lexicographic order of the limbs is the order of
  the values (`lexlt_iff`, `lexmax_value`): the product's case table and its maximum need no sum;
- a prefix of an upper expansion is one, and still an upper bound (`truncate`): conversion to fewer
  limbs is truncation, and gives the tightest narrower state.

The interval is two upper expansions, $U$ (value $b$) and $N$ (value $-a$), for $[a, b]$; in registers
$R_i = (u_i, n_i)$, lane 0 the upper bound; in memory $u_0, n_0, u_1, n_1, \ldots$, as the
experimental header stores them. The states are the two-limb ones with $k$ limbs: NaN heads for the
empty set (later limbs NaN or zero); $(+\infty, 0, \ldots, 0)$ for an unbounded side; zero later limbs
after a head $\pm\Omega$.

**The vocabulary** *(proposed)*: written once over lists, in a new file
`proofs/theories/IeeeUpwardVocabularyK.v`, beside the two-limb one: `upper_exp l` (finite limbs, each
adjacent pair an `upper_pair` of [the two-limb vocabulary](upward-multi.md#the-vocabulary), zero later
limbs after a head of magnitude $\Omega$), `upward_bound_k l` (an `upper_exp`, or $+\infty$ followed
by zeros), `xval_k`, `upward_empty_k`, `upward_k U N`, `in_upward_k U N x`, `upward_bounded_k`. The
generated statements of four limbs apply them to the lists of their arguments (`[u0; u1; u2; u3]`),
so that every lemma about states (the counterpart of `IeeeUpward2Facts.v`) is proved once for every
$k$; at $k = 2$ the vocabulary is equivalent to the two-limb one (a lemma, which keeps the two-limb
statements as they are).

## The networks

Every operation rounds upward. The sources: the two-limb blocks ([JMP17](phase0/references.md#jmp17)'s
accurate double-word sum, with every two-sum rounded upward, `Upward2RealSum.v`); Knuth's and Møller's
2Sum ([Knuth, TAOCP](phase0/references.md#knuth-taocp), [Møller 1965](phase0/references.md#moller65)),
Dekker's Fast2Sum ([Dekker 1971](phase0/references.md#dekker71)) and when their error is a number
under rounding upward ([BGM17](phase0/references.md#bgm17), Lemmas 2.4 to 2.6); the renormalization
by repeated vector sums ([JMMP16](phase0/references.md#jmmp16); Priest 1991, [References](#references));
the summation of partial products by levels, as in the quad-double product
([QD](phase0/references.md#qd), no code taken; MPT16 in [References](#references) is a generic
product summed by levels, under rounding to nearest, cited for comparison only). No code is taken
from any of them; the networks are the probe's (`py/upk.py`, `cpp/toy.hpp`), written for this
library.

### The building blocks

| Block | Computes | Its error term exact (needed for the width bound only) |
|---|---|---|
| `two_sum(a, b)` | $s = \mathrm{RU}(a + b)$ and the smaller of Knuth's two error terms | when the error is a number of the format: not always under rounding upward (BGM17, Lemma 2.6: not when the smaller operand is positive and far below) |
| `fast_two_sum(a, b)` | $s$ and $\mathrm{RU}(\mathrm{RU}(a - s) + b)$ | for $\lvert a\rvert \ge \lvert b\rvert$, under the same condition (the first step is exact: BGM17) |
| `two_sum_nonpos(a, b)` | `fast_two_sum(min, max)` | for $a, b \le 0$: always (`two_sum_nonpos_exact`, `Upward2RealSum.v`) |
| `two_sum3(a, b)` | $s$, $r = \mathrm{RU}(a - s)$ (exact for $\lvert a\rvert \ge \lvert b\rvert$), then `fast_two_sum`$(r, b)$: the error of the sum as two numbers | where the networks use it (the experimental `renorm4_mul`'s idiom): *argued*, and measured with no loss; to be proved with the width bound |
| `heads(x0, y0, m)` | $\mathrm{RU}(x_0 + y_0)$ and $m$ numbers whose sum is at least its error: `two_sum`'s error, then the cascade of the four-limb header (`two_sum_cascade`) | the cascade covers the case where `two_sum`'s error is not a number (heads far apart): *argued*, the two-limb page's [literature table](upward-multi.md#the-literature-relied-on) |
| `renorm(b, k)` | $k$ limbs from a list of terms: vector sums from the last term up, each pass making one limb, its errors (at most zero) the next pass's terms; the pass that makes the last two limbs keeps no error | — (its last sum is rounded) |

Each is an upper bound for **any** inputs: every operation rounds up, and the only terms dropped are
errors of sums rounded up, which are never positive ([What needs one](upward-multi.md#what-needs-one)).
This is why soundness needs no lemma of exactness, for every $k$.

### The sum

`add_k(x, y, m)` with $m = k - 1$ (the probe's [Algorithms](https://github.com/danielepanozzo/kairn/blob/main/experiments/upward-k/README.md#2-algorithms)):

1. the heads: $s_0$ and the cascade $c_1, \ldots, c_{k-1}$ (`heads`);
2. the other limbs: $s_i, e_i = $ `two_sum_nonpos`$(x_i, y_i)$, $i \ge 1$, exact;
3. the levels: level $j$ holds $c_j$, $s_j$, $e_{j-1}$ and the errors carried from level $j - 1$;
   levels $1..k-1$ are gathered by `two_sum_nonpos` (exact: every term is at most zero), their errors
   carried one level down; level $k$ is summed rounded up into one number;
4. the head step $v, g = $ `two_sum`$(s_0, t_1)$;
5. `renorm`$([v, g, t_2, \ldots, t_k], k)$, `two_sum` at the top.

127 operations per lane at $k = 4$ (`qadd_accurate`: 118); 30, 73, 196, 280, 493 at $k = 2, 3, 5,
6, 8$. With $m = k - 2$ at $k = 2$ it is the shipped `add_r`, operation for operation (machine-checked,
`add_k_2_is_add_r`); the type uses $m = k - 1$, which at $k = 2$ gathers level 1 exactly too: a
different, more accurate network than `add_r`, so the four-limb type does not change the two-limb one.
Accuracy (measured, the probe): within $3.24\,u^4|v|$ exhaustively at $p = 3$ (`qadd_accurate`:
3.22) and $2.8\,u^4|v|$ in binary64 (`qadd_accurate`: 11.2); in binary64 within $2.8u^k|v|$ (with
$2\eta$ more near underflow) for every $k$ from 2 to 8.

### The product

`mul_k(P, Q)`, one lane of the interval product (both operands of nonnegative value with tails at
most zero, or the mirror the case table uses for the other bound), as repaired by this page:

1. $p = \mathrm{RU}(P_0 Q_0)$ and its error $e = $ `fms_ru`$(P_0, Q_0, p)$ (exact without
   underflow).
2. For each level $j = 1, \ldots, k - 2$ and $i = 0, \ldots, j$: the product $m_{i,j-i} =
   \mathrm{RU}(P_i Q_{j-i})$ and its error by `fms_ru`, which goes to level $j + 1$.
3. Levels $k - 1$ and below: one chain of fused operations, from the lowest level up, and within a
   level from the larger index of $P$ down (the probe's order).
4. **Levels $1..k-2$, products first** *(the repair)*: the products by a head ($i = 0$ or $i = j$:
   at most zero in both lanes) by `two_sum_nonpos`; then the products of two tails ($0 < i < j$:
   at least zero in the first lane, at most zero in the mirror) by `two_sum3` at levels up to
   $k - 3$ and `two_sum` at level $k - 2$; apart, the errors of the level and the errors carried from the level above (all at most
   zero) by `two_sum_nonpos`; then the two partial sums by `two_sum_nonpos` where the level has no
   product of two tails ($j = 1$), `two_sum3` or `two_sum` otherwise. Every error goes one level down.
5. **Level $k - 1$, the chain first** *(the repair)*: one sum rounded upward from left to right,
   in the order the chain, the level's errors, the errors carried from level $k - 2$ (the probe's
   order: the errors, the carries, the chain last).
6. `renorm`$([p, t_1, \ldots, t_{k-1}], k)$ with `fast_two_sum` at the top, `two_sum` below and
   `two_sum3` at the positions up to $k - 3$.

At $k = 2$ steps 2 and 4 are empty and step 5 adds two terms, so this is the shipped `pair_mul`:
the same operations and values, the last sum's two operands in the other order (measured on every
lane case of the exhaustive run at $p = 5$; in Rocq a rewrite by the commutativity of the sum, where
the probe's `mul_k` was `pair_mul` term for term). Operations per lane: 9, 40,
111, 249, 466, 1197 for $k = 2, 3, 4, 5, 6, 8$ (the probe's `mul_k`: 9, 40, 110, 239, 442, 1130;
`qmul`: 108). The growth is cubic ($k^2$ partial products, each gathered across levels).

### The product's accuracy

The probe measured its product at up to 1.8 times `qmul`'s error and did not look into why. This page
did (the probe's README, section 13, and its programs `cpp/hybrid.hpp`, `cpp/mulv.hpp`,
`py/mulfix.py`, `py/sample_mul.py`).

**Where the error comes from.** In the worst case of the exhaustive run at $k = 4$, $p = 3$
($x = (1.25, -0.21875, -0.02734375, -0.00341796875)$, $y = (1.25, -0.21875, -0.015625,
-0.00146484375)$, excess $67\,u^4|v|$), the result is $(1.25, -0.21875, 0, 0)$ where the exact
product rounded upward limb by limb is $(1.25, -0.21875, -0.015625, -0.00085\ldots)$. A trace of
every rounding (`py/mulfix.py`'s model) shows why: the probe's product summed level 2 with every
term that is at most zero first and the positive $p_1q_1$ last, so its partial sums reached $-0.14$
before $p_1q_1$ cancelled them, and the rounding errors of those large partial sums, carried to
level 3, were large; level 3, summed with the errors and carries first and the chain (positive here)
last, rounded partial sums as large as $-0.047$ before the chain cancelled them, losing about
$0.012$ in all. `qmul` sums the products of a level first (where $p_1q_1$ cancels $p_0q_2 +
p_2q_0$ at once), the errors apart, and combines the two; and it sums level 3 from its chains up.

**Which part costs what.** Hybrids of the two networks at $k = 4$, each part taken from one or the
other, every pair of canonical expansions at $p = 3$ (5.9 billion pairs, the two lanes of the interval
product, 3.0 billion lane cases; `cpp/hybrid.hpp`), the worst excess in $u^4|v|$:

| Level 2 gathered | Level 3 summed | Renormalization | Worst, first lane | Worst, mirror lane |
|---|---|---|---|---|
| `qmul`'s | `qmul`'s | `qmul`'s | 37.67 (`qmul`) | 37.34 |
| the probe's | `qmul`'s | `qmul`'s | 53.74 | 45.14 |
| `qmul`'s | the probe's | `qmul`'s | 45.01 | 33.09 |
| the probe's | the probe's | `qmul`'s | 66.99 | 43.97 |
| either | either | the probe's | as with `qmul`'s | as with `qmul`'s |

(The hybrid with every part `qmul`'s is `qmul` and the one with every part the probe's is the probe's
`mul_k`, on every lane case: the identities checked in the same run.) So both the gathering of level
$k - 2$ and the sum of level $k - 1$ matter, and the renormalization does not.

**The repair, generically.** `mul_kv(P, Q, flags)` (`cpp/mulv.hpp`, `py/mulfix.py`) is the probe's
`mul_k` with each change switchable; flags 0 is `mul_k` (checked on every lane case at $k = 2, 3$
and every third first operand at $k = 4$). "ORDER" is step 4 above and "CHAINFIRST" step 5; also
tried: "TREE" (the last level as a balanced tree), "SPLIT" (the chain cut in two at level $k - 1$,
`qmul`'s $c_3$ and $c_4$) and "PAIRS" (the last level as `qmul` sums it: the chain, then the errors
and carries added from the end of their list two at a time). Worst excess in $u^4|v|$ at $k = 4$,
first lane and mirror lane:

| Variant (flags) | Exhaustive, $p = 3$ | Binary64, 12 000 pairs |
|---|---|---|
| the probe's `mul_k` (0) | 66.99, 43.97 | 81.3, 111 |
| ORDER (1) | 45.01, 33.09 | 48.9, 111 |
| ORDER, TREE (3) | 57.75, 37.23 | 57.3, 86.8 |
| ORDER, SPLIT (5) | 63.17, 36.14 | 80.8, 111 |
| ORDER, TREE, SPLIT (7) | 57.07, 38.19 | 57.3, 86.8 |
| **ORDER, CHAINFIRST (9): the repair** | **35.58, 32.94** | **38.7, 65.7** |
| ORDER, PAIRS (17) | 44.99, 35.39 | 38.7, 65.7 |
| ORDER, SPLIT, PAIRS (21) | 45.37, 38.04 | 38.7, 70.6 |
| `qmul` | 37.67, 37.34 | 38.7, 70.6 |

(Binary64: `py/sample_mul.py`, 2000 pairs in each of the six classes of the probe's samples, exact
rational arithmetic; the largest over the classes with $|v| \ge 2^{e_{\min} + p(k+1)}$.) At the
other sizes, the same measures (exhaustive at $k = 2$ and 3; binary64 with 300 pairs per class at
$k \ge 5$), first lane and mirror lane; at $k = 2$ every variant is `pair_mul` on every lane case
(checked exhaustively at $p = 5$):

| $k$, measure | the probe's `mul_k` | ORDER (1) | the repair (9) | ORDER, PAIRS (17) |
|---|---|---|---|---|
| 2, exhaustive $p = 5$ | 12.1 (both lanes) | the same network | the same network | the same network |
| 2, binary64 | 13.3, 10.9 | the same | the same | the same |
| 3, exhaustive $p = 3$ | 18.96, 14.22 | 18.96, 14.22 | 13.23, 14.22 | 14.16, 14.22 |
| 3, exhaustive $p = 4$ | 28.5, 27.84 | not run | 28.5, 27.16 | not run |
| 3, binary64 | 23.2, 37.0 | 23.2, 37.0 | 18.2, 32.1 | 17.5, 32.1 |
| 5, binary64 | 200, 236 | 116, 126 | 58.6, 94.8 | 58.6, 94.8 |
| 6, binary64 | 542, 637 | 174, 195 | 96.4, 149 | 118, 195 |
| 8, binary64 | $1.29\cdot10^{4}$, $1.73\cdot10^{4}$ | 640, 871 | 331, 683 | 331, 683 |

The repair is at least as accurate as `qmul` in every measurement at $k = 4$, and as accurate as
PAIRS or more at every size but in one cell ($k = 3$, binary64, first lane: 18.2 against 17.5), with
one sum from left to right where PAIRS has a nested order: it is the one this page adopts
*(proposed)*. It is never less accurate than the probe's product; at $k = 3$, $p = 4$ the worst case
is the same for both (28.5, the same operands, each with two significant limbs). It also slows the growth of the measured constant with $k$, from about threefold per
limb to about twofold: at $k = 8$ it is 25 to 40 times smaller than the probe's. None of the variants
changes soundness: every one is an upper bound for all inputs, with the last pair canonical by
construction (checked on every result of the runs).

**Why the order matters.** Under rounding upward each rounding error of a sum is at most one unit
in the last place of the partial sum it rounds, so an order whose partial sums stay small loses
less (the classical error bound of recursive summation in terms of its partial sums,
[Higham](phase0/references.md#higham), chapter 4). In both changes terms of opposite signs meet before the partial sums grow: gathering the
products of a level first lets the positive products of two tails cancel the negative ones before
any error is taken, so the carried errors are those of the level's value, not of its largest terms;
and adding the chain first (it holds the positive products of two tails of level $k - 1$ in the
first lane) lets it cancel the errors and carries as they come. This is *argued* from the trace
and the measurements, not proved; the width-bound proof will need its own analysis of the levels
(W3; done at $k = 3$ and 4 by step W3, `mul3_core` and `mul4_core`, the probe's README, section
17). Neither change adds a rounded term. The cost is one operation per lane at $k = 4$
(`two_sum` in place of `two_sum_nonpos` where the products of a level meet its errors), 10 at
$k = 5$, 24 at $k = 6$, 67 at $k = 8$ (more `two_sum3` steps, whose errors are two numbers).

### The other kernels

Each is a definition for every $k$, listed by the operation of the type; the four-limb names are the
two-limb ones with `_4`.

| Operation | Kernel | Network |
|---|---|---|
| `x + y` | `upward_add_4` | `add_k` on each lane, the test and the fallback, the specials |
| `x - y` | `upward_sub_4` | the same on $y$'s lanes exchanged (a swap: exact) |
| `-x` | `upward_neg_4` | the lanes exchanged |
| `x + t`, `x - t` | `upward_add_num_4` | `add_k` with $y = (t, 0, \ldots, 0)$, traced with the operations on a zero that are exact on real numbers left out (a lemma for every $k$: the traced network equals `add_k` on that operand), and the select for a $t$ that is not finite |
| `x * y` | `upward_mul_4` | the two-limb case table on the heads' signs (it does not depend on $k$), `mul_k` per lane, the test and the fallback, and the clamp; where both operands contain zero, two candidates, each so guarded, and their `lexmax`; the slow path below |
| (the slow path) | `upward_mul_special_4` | the one-limb product `upward_mul_1` on the heads, each bound padded with three zeros ([below](#the-products-slow-path)) |
| `x * t` | `upward_mul_num_4` | `mul_k` with $Q = (\lvert t\rvert, 0, \ldots, 0)$ traced as for the sum with a number, the lanes exchanged for $t < 0$; the test and the fallback, and the clamp |
| `sqr(x)` | `upward_sqr_4` | `mul_k` of $(M)$ by $(M)$ and its mirror, $M$ the `lexmax` of the two bounds, as `sqr_r` at two limbs; the test and the fallback, and the clamp |
| `width(x)` | `upward_width_4` | lane 0 of `upward_add_4`$(x, -x)$: the head, after the test and the fallback (a head of a list that is not canonical may exceed the rounding of its value) |
| `radius(x)` | `upward_radius_4` | `mul_ru`$(w, $ `const up(1/2)`$)$ |
| constructors | `upward_make_4` | `make_r` padded with zeros: exact selects |
| conversions | `upward_from_upward1_4`, `upward_to_upward1_4`, `upward_from_upward2_4`, `upward_to_upward2_4` | padding with zeros and truncation: exact moves |
| `from_interval` | `upward_from_interval_4` | each bound of the default `Interval<double, 2>` peeled into $k$ limbs: $z_0 = \mathrm{RU}(v)$, then each limb the rounding up of the exact rest, by `fast_two_sum` steps rounded up (the experimental `peel`) |
| `to_interval` | composition | `upward_to_interval_2(upward_to_upward2_4(x))` |
| `lower()`, `upper()` | `upward_bounds_4` | $-n_0$ and $u_0$ |
| predicates | `upward_empty_4`, `upward_positive_4`, `upward_negative_4`, `upward_zero_4` | tests of the heads (exact by `head_round`) |
| `abs(x)` | `upward_abs_4` | stage S1 ([below](#the-exact-operations-of-stage-s1)): the two bounds compared lexicographically, the greater selected whole for lane 0 and the smaller, raised to zero, for lane 1 |
| `(min)(x, y)`, `(max)(x, y)` | `upward_min_4`, `upward_max_4` | stage S1: each side's bounds compared lexicographically (the lower bounds through their negations) and selected whole; the empty set after a test |
| `ieee1788::less`, `ieee1788::strictLess` | `upward_rel_less_4`, `upward_rel_strict_less_4` | stage S1: the same comparisons, as masks |
| `is_common()` | `upward_common_4` | stage S1: both heads below $+\infty$ |
| arrays `add`, `sub` | `upward_add_4`, `upward_sub_4` | the packed printers on the same listings |
| arrays `mul` | `upward_mul_4` | element by element, the packed printing of the operator's listing (decision 17) |

*(As built, step G3.)* Each candidate of a product is guarded (the test of the invariant and the
fallback) and clamped (later limbs zero after a head not below $\Omega$) before the lexicographic
maximum of the two candidates where both operands contain zero; the rows above said "two candidates
and `lexmax`; the test and the fallback", the maximum first, as this page was first written. The
maximum is one of two canonical candidates, so it needs no test of its own
(`Invariant.test_the_maximum_takes_guarded_candidates` in `gen/tests/test_upward4.py` checks the
listing's data flow).

That is 21 kernels at $k = 4$: the two-limb list without the arrays' `upward_mul_sel2_2` and
without a kernel for `to_interval` (a composition in the type), with `upward_from_upward2_4` and
`upward_to_upward2_4` added; stage S1 added the six of its exact operations (27 in all). A square network with fewer products (the
experimental `qsqr` has 14 products against `qmul`'s 22) and a `sel2` form for arrays are later,
optional steps if the speed gate asks for them; each would be one more network to prove.

### The exact operations of stage S1

*(Stage S1, 2026-12-14.)* The six kernels of the table's last rows are those of two limbs
([The exact operations of stage S1](upward-multi.md#the-exact-operations-of-stage-s1) of the
two-limb page, whose four points hold here as written), on bounds of four limbs. The functions of
`upward_k.py` that write them (`lexless`, `kernel_abs`, `kernel_min`, `kernel_rel_less`,
`kernel_common`) are written for any $k$ and printed at $k = 4$; the generic type does not have
them (below). As choices of the work:

1. **The comparison of two bounds of four limbs** is the lexicographic order of their limbs, the
   first limb that differs deciding: `lexless` writes it as $x_0 < y_0 \lor (x_0 = y_0 \land (x_1 <
   y_1 \lor (x_1 = y_1 \land \dots)))$, the last comparison $\le$ for the order $\le$. For two
   canonical upper expansions this is the order of their values (`lexlt_iff` of
   `UpwardKRealInvariant.v`, for every $k$); the bound $(+\infty, 0, 0, 0)$ is above every finite
   bound by its head and equal to itself by its zeros. No limb is computed, so the kernels are exact
   and their statements assume nothing of `min_nl`, `max_nl` or the tests of sign.
2. **The lower bounds through their negations**, as at two limbs (rule P2): the listings compare
   the registers $(u_i, -n_i)$ of the two operands, and a select takes all four limbs of a bound
   from one operand, with one mask.
3. **The proof** (`IeeeUpward4Order.v`) is at four limbs, on the generated model, by the same
   argument as `IeeeUpward2Order.v`: the lexicographic comparison of the limbs equals the
   comparison of the bounds as extended real numbers, an empty operand's NaN heads make every
   comparison false, and the selected bounds are bounds of the operands, so the result is
   canonical; the sets (`xabs_set`, `xmin_set`, `xmax_set` of `IeeeUpwardExtremes.v`) and the
   relations (`IeeeUpwardOrder.v`) are those of the one-limb proofs, on extended reals.

**Not for every $k$.** The type of any number of limbs, `Interval<T, K>` of `kairn/upward_k.hpp`,
has none of the six. Its kernels are printed from `gen/kairn_gen/upward_generic.desc`, whose entry
points return states; the six would need entry points that return masks, recursive comparisons over
lists in the description, statements of a new form in `UpwardKStatements.v` and proofs over lists
for every $k$, which is not the "comes for free" of the owner's decision; an estimate of three to
five days ([What stage S1 leaves out](upward-multi.md#what-stage-s1-leaves-out), point 5, with the
evidence on the operations that neither two nor four limbs have).

## The invariant, its test and its fallback

### What holds by construction, and what is tested

Every network above gives, for any inputs (machine-checked for the generic sum in the probe:
`add_k_upper`, `add_k_format`, `add_k_tail_nonpos`, `add_k_last`): an upper bound of the exact
result, numbers of the format, later limbs at most zero, and **the last pair upper-normalized** (the
last renormalization pass ends with `two_sum` or `fast_two_sum`, whose output is an upper pair for
any inputs). For $k = 2$ that is the whole invariant, which is why the two-limb type needs no test.
From $k = 3$ the other pairs are not guaranteed: rarely on random operands, but on most deep
cancellations (the probe: 1972 of 2000 at $k = 4$ in binary64). So each lane of a result is tested:
$\mathrm{RU}(z_i + z_{i+1}) = z_i$ for $i = 0, \ldots, k - 3$ ($k - 2$ sums and comparisons per lane,
the last pair being free), with the specials' test of the head.

### The fallback

*(Decision 16, with $N_k = k - 2$, two passes at four limbs; it generalizes decision 5's F-A.)* Lane
by lane, where the test fails and the head is finite and below $\Omega$:

1. renormalize the result again, `renorm` with `two_sum` at the top, up to $N_k$ times, keeping the
   first result that passes the test;
2. if none passes, the **two-limb normalization**: `two_sum`$(z_0, $ the rounded-up sum of $z_1,
   \ldots, z_{k-1})$, padded with zeros, which is canonical by construction.

The fallback is a cold path, printed as a function of its own (the printers' cold functions), so its
operations cost nothing where the test passes. Special values and overflow take the specials' selects
as at two limbs ([The IEEE layer](#the-ieee-layer-at-four-limbs)).

**What is proved.** Soundness for **any** $N_k$: the guarded sum is canonical, an upper bound, and
of $k$ limbs, whatever the network's result (`gadd_correct` through `safe_n_correct`, machine-checked
in the probe for every $k$ and every number of passes). So stage 1 does not depend on how many passes
suffice.

**What is measured** (this page's runs, the probe's README section 13; `cpp/exhaustive.cpp` mode
`passes`): for every result of `add_k` that fails the test, the passes until it passes.

| $k$, format | Results | Not canonical | Passes needed: 1, 2, 3, 4 | Not canonical after $k - 2$ passes |
|---|---|---|---|---|
| 3, $p = 3$ | $1.9\cdot10^{8}$ | 231 348 | 231 348 | 0 |
| 3, $p = 4$ | $2.0\cdot10^{10}$ | 5 952 232 | 5 952 232 | 0 |
| 4, $p = 3$ | $5.9\cdot10^{9}$ | 24 000 916 | 22 595 834; 1 405 082 | 0 |
| 5, $p = 2$ | $3.1\cdot10^{9}$ | 37 644 312 | 33 207 352; 3 483 180; 953 780 | 0 |
| 6, $p = 2$ (every second $x$) | $6.9\cdot10^{9}$ | 126 054 596 | 112 227 392; 10 544 308; 2 479 178; 803 718 | 0 |

In every run only the first pair $(z_0, z_1)$ ever failed, before and after each pass, and every
result was canonical after at most $k - 2$ passes. Its excess then, far from underflow: none at
$k = 3$, 4 and 6 (these deep cancellations have exact values that fit in $k$ limbs), at most
$25.9u^5|v|$ at $k = 5$ with $p = 2$, a precision far below any width bound's minimum. The probe's
binary64 samples agree (300 deep cancellations per $k$: at most 1, 2, 3, 4, 6 passes at $k = 3, 4, 5,
6, 8$). Decision 5's F-A (one pass, then two limbs) is the case $N_k = 1$. At $k = 4$ it reached its
two-limb path on exactly the results that needed two passes (1 405 082 exhaustively; 892 of 2000
deep cancellations in binary64), and there it lost nothing measured: the two-limb result was exact
(its value the exact sum) in every such case far from underflow (those values have at most two
significant limbs). So at $k = 4$ the two choices gave the same results in every measurement; what
separates them is what can be proved, and the larger sizes: from $k = 5$ F-A's two-limb path gave
results $10^{82}$ to $10^{178}$ times $u^k|v|$ above the exact value in binary64 (the probe): sound,
but useless. (The exhaustive runs at $k = 5$ and 6, $p = 2$, barely show that loss: relative to
$|v|$ F-A's worst is the passes' there, and relative to the operands it is 2 and 8 times theirs,
$1.98u^5(|x| + |y|)$ and $8.03u^6(|x| + |y|)$. Formats of two bits are too narrow for more; the
binary64 samples are the evidence.)

**Proved since (step P1 of the probe, 2026-12-09): L-passes for the sum.** For every $k \ge 3$ and
every number of gathered levels, from precision 4 and with $2k + 1 \le 2^p$, the guarded sum of two
canonical operands returns a pass $i \le k - 2$ of the network's result, canonical, with the
network's value exactly, and never reaches the two-limb normalization (`gadd_k_passes`,
`UpwardKRealPassesNet.v`; `add_k_P`, the hypothesis `P_hyp` on the network's result; the passes
themselves exact, `UpwardKRealPasses.v`). The two hypotheses on the precision are the proof's (the
measurements find no failure where they fail); they hold in binary32 and binary64. Nothing of the
kind is proved for the product, which needed no pass in any measurement. The rest of this paragraph is
the plan as it stood before.

**What was not proved, and why the width bound needs it (lemma L-passes).** That $N_k = k - 2$ passes
always suffice. The natural argument, "each pass fixes at least the topmost failing pair", is false:
in every case that needed two passes the first pass left the same pair failing. An argument that
fits the measurements: a failing pass lowers the head by at least one unit in the last place (its
vector sum of the later limbs is at most $z_1$, and $z_0 + z_1 \le \mathrm{pred}(z_0)$), and the head
stays at least the rounding up of the value; the head can be too high only by the rounding errors of
the vector sum, which shrink by a factor of about $(k - 2)u$ from one pass to the next, so the number
of passes is about the number of levels a cancellation exposes, at most $k - 2$. That is *argued*,
not proved. The width bound needs it: if the two-limb normalization were reached inside the
hypothesis of the width bound, the result would be only two-limb accurate. **The plan**: the
width-bound stage proves L-passes for every $k$ (step W1 of the [work breakdown](#work-breakdown));
if it proves only a larger number $N'_k$, the listing takes $N'_k$ passes, which costs nothing on the
fast path and changes no soundness proof; if it proves none, the width bound falls back to a
per-size proof at $k = 4$, where two passes are a fixed shape ([Risks](#risks)).

## Claims

### Stage 1: soundness, at $k = 4$ and every $k$

For every kernel, in the shapes of the two-limb statements ([Statements](upward-multi.md#statements))
with the vocabulary over lists: the sums, differences and products (and the sums and products with a
number, the square): **I1** the result is a canonical state, **I2** empty exactly when an operand is,
**I3** containing every result on members, **I5′** a bounded result has every member of the range
within $\Omega$; no I4′. The width and the radius: NaN for the empty set, $+\infty$ for an unbounded
interval, at least the exact width. The exact kernels (constructor, conversions, bounds, predicates):
the two-limb claims (`makes_interval`, `same_set`, `encloses_interval` with tight rounded bounds,
`certain`). `upward_from_interval_4`: `encloses_interval` with I1 to I3, I5′, and the outward
tightness of the two-limb claim with $A = (2u)^4 = 16u^4$, $B = 0$ in place of $4u^2$ (*argued*:
each limb is the rounding up of the exact rest, so the excess is the last limb's rounding error,
at most $2u$ times that limb; the two-limb proof generalized). It is exact where the bound, a
number of the default type, has at most four significant limbs, which is the usual case.

**On all values**: finite limbs, zeros of both signs, infinities, NaN, overflow, as at two limbs. **For
every precision**: none of the generic soundness lemmas has a hypothesis on the precision (the
probe's), nor had the two-limb soundness conjuncts but the products'. The real-model theorems are
generic; each four-limb statement is proved through the per-size IEEE layer. The exception is
decision 22: the IEEE layer of the products `upward_mul_4`, `upward_mul_num_4` and `upward_sqr_4`
(their fast path's lemma of magnitudes) may need a minimum precision, at most 24, chosen by the step
that proves them; the two-limb products' statements hold from precision 7 for the same reason. Step
G5b chose 4 for `upward_mul_4` and `upward_sqr_4`, which are false at precision 1, and none for
`upward_mul_num_4` ([The minimum precision of the products](#the-minimum-precision-of-the-products)).

### Stage 2: the width bound

*(Found by the steps W1, W2, W3 and G5b, 2026-12-09 and 2026-12-10; the plan as first written
follows these paragraphs and is refuted where said.)* **The claim relative to the result is false for the
sum**: after a cancellation of a whole limb the excess of the guarded sum's result is relative to
the operands, not to the result. In binary64 the family of the probe's README, section 14.1, gives a
sum whose exact value is $17 \cdot 2^{-268}$ and whose upper bound is $24 \cdot 2^{-268}$, $7/17$ of
the exact value above it, with operands near $1/2$; another family reaches $2^{106} - 1$ times the
exact value (section 14.1); no constant $A_4$ holds. The cause is the last level's rounding, at the
scale of the operands (section 14.2). `gen/tests/test_upward4.py` pins the first family through the
listings. **The claim relative to the result is false for the product near underflow**: where the
operands' later limbs are so small that their products underflow, a few $\eta$ reach the top
`fast_two_sum`, whose error under rounding upward is not a number, and the bound is about $u^2|v|$
above $v$, far above $u^4|v|$ when $|v|$ is far above $\eta$ (binary64: $x = [h/2, h + l]$, $h =$
`0x1.004p-400`, $l = -2^{-700}$, the upper bound of $x \cdot x$ is about $2^{-106}|v|$ above $v$;
`WidthBound.test_the_tiny_tails`). Step W3 found that the result need not be near underflow, only
the products of the tails: in binary64 $x = y = (0.875, -2^{-1074}, 0, 0)$, $|v| \approx 0.766$,
give an upper bound of $x \cdot y$ about $1.3u^2|v|$ ($2^{-106}$) above $v$, the accuracy of two
limbs (the products of a head by a tail round up to 0, the product of the two tails up to $\eta$,
and the renormalization rounds the head up by one unit in the last place, which the second limb
takes back but for one unit in its own; the probe's README, section 17;
`WidthBound.test_a_tail_of_one_eta` pins it through the listings).

**What holds instead**: for the sum, the mixed bound $E \le
D_k(u^k|v| + u^{k+1}(|x| + |y|))$ (decision 21), proved in the real model for every $k \ge 3$ with no
term in $\eta$ (`UpwardKRealSumExcess.v`: `gadd_excess_mixed`, $D_3 = 4480$, $D_4 = 66176$; with
`gadd_excess_operands`, `gadd_excess_result` for $|v| \ge u(|x| + |y|)$, and `gadd_width`; measured
at most 6.53 in place of $D_4$). For the product, $0 \le E \le A_ku^k|v|$ under the condition on the
operands' limbs of decision 24, at every size of the result, with containment only outside it
(decision 23): proved in the real model at $k = 3$ and 4 from precision 7 by step W3, with $A_3 =
768$ and $A_4 = 10752$ and no term in $\eta$ (`UpwardKRealMulExcessLimbs.v`: `mul3_limbs`,
`mul4_limbs`, and the width of two lanes, `mul3_limbs_width`, `mul4_limbs_width`, and the case where
both operands contain zero, `mul3_limbs_zero`, `mul4_limbs_zero`; the network's result is canonical,
so the guard takes no pass). The condition, on operands $(a_0, a_1, \ldots)$ and $(b_0, b_1, \ldots)$:
$\eta \le \rho^{k+1}|a_0b_0|$, $\rho = 2u$, that is a heads' product of at least $2^{-866}$ at three
limbs and $2^{-814}$ at four in binary64; and, when both second limbs are nonzero with a positive
product, $|a_0b_1| + |a_1b_0| \ge 16\eta$ at three limbs, $64\eta$ at four. The example above is
outside it ($|a_0b_1| + |a_1b_0| = 1.75\eta$), and so is the one of `WidthBound.test_the_tiny_tails`.
The theorems are stated over the shapes of the operands of one lane (`lane3`, `lane4`: both canonical
of values $\ge 0$, or one of them the negation of such a list), not yet linked to the case table of
the kernels. The forms with a threshold on the result that the proof gave first (`mul3_lane`,
`mul4_lane`, $|v|$ at least 64, resp. 1024, in the lane of two operands $\ge 0$) are kept. Measured
where the condition holds: at most $37.6u^3|v|$ and $75.7u^4|v|$ (the probe's README, section 17).
**The product's bound is false for the generic product from $k = 6$**: from $k = 5$ the level 2
gathers its products by `two_sum3`, where a positive product of two tails far below the level's
largest loses about $\rho^3$ times the largest, below $u^5|v|$ and far above $u^6|v|$ (binary64:
$E/(u^6|v|) \approx 5.5 \cdot 10^{11}$); $k = 5$ is neither proved nor refuted. So the product's bound
is proved per size, on the generic definitions instantiated at $k = 3$ and 4, not for every $k$.
Neither the sum's bound nor the product's is carried to the IEEE statements: the four-limb kernels'
statements are stage 1's, and claim no width.

Each bound of the result within $A_k u^k\lvert v\rvert + B_k\eta$ of the bound $v$ of the exact
range, for bounded operands whose exact bounds are at most $2^{e_{\max} - 1}$ in magnitude (the
two-limb hypothesis), and the width's and the radius's claims with the sum's constants. *(Proposed:)*
the precision hypothesis on this conjunct only, so that stage 1's conclusions keep holding for every
precision.

| | Sum ($m = k - 1$) | Product (repaired) |
|---|---|---|
| Expected proved $A_4$ | about $2^9$ ($8k2^k$, the probe's argued form; it gives the proved 64 at $k = 2$) | about $2^{10}$ ($c\,k^2 2^k$ roundings of the last levels; argued, rough) |
| Expected proved $B_4$ | at most $2^6$ | at most $2^6$ |
| Measured worst, exhaustive ($p = 3$) | 3.24 | 35.6 (both lanes) |
| Measured worst, binary64 | 2.8 | 65.7 (both lanes; first lane 38.7) |
| Ratio, expected to measured | about 160 | about 16 |
| Two-limb, for comparison | proved 64, measured 4.9 (13) | proved 40, measured 12.4 (3.3) |

*(Since, 2026-12-10: the sum's form is the mixed bound of decision 21, proved with $D_4 = 66176$,
about $2^{16}$, and $B_4 = 0$; measured at most 6.53 (the probe's README, section 16). The
product's form is that of decisions 23 and 24, proved at $k = 3$ and 4 with $A_3 = 768$ and $A_4 =
10752$, about $2^{13}$, and $B = 0$ under the condition on the limbs; step W1's searches bound the
constants below, $A_3 \ge 61$ and $A_4 \ge 127$ in binary64 (section 14.4), not saturated
(section 17).)*

At $u^4 = 2^{-212}$ an $A_4$ of $2^{10}$ is a relative bound of $2^{-202}$: the looseness costs ten of
the 212 bits, against nothing measured so far that uses them. Sharper constants cost proof effort,
per size; the generic proof's constants are accepted (decision 18).

**Relative to the bound, not to the operands** *(refuted for the sum: above, and decision 21)*. The two-limb page's outline expected the four-limb
sum's width bound relative to the operands, $A_4(|x| + |y|)$, because F-A's two-limb path loses the
bits a deep cancellation exposes. With $m = k - 1$ and $N_k$ passes the measured excess is relative to
the result even under deep cancellation (the probe: within $3.24u^4|v|$ exhaustively and $2.8u^4|v|$
in binary64 over all results; this page's runs: no excess at all on the results that needed the
passes, far from underflow, at $k = 3$, 4 and 6, and at most $25.9u^5|v|$ at $k = 5$ with $p = 2$). So the claim aimed for is relative to $v$; it needs L-passes and
the exactness of the gathered levels under cancellation (the generic form of the two-limb
`sum_exact_or_big`). If that second argument fails, the sum's claim falls back to the operands'
magnitude, which needs neither (the [Risks](#risks)).

**The minimum precision** of stage 2: what the proofs need, expected between 6 and 12 (the two-limb
bounds needed 6 and 7; the generic magnitude invariant needs room for $k$ levels); checked by the
oracle on the emulated formats above it. Binary64 is far above. *(Since: the sum's mixed bound is
proved from precision 4 with $2k + 1 \le 2^p$, the hypotheses of L-passes.)*

## The generator and the proofs

### One description for every $k$

*(Proposed.)* A module `gen/kairn_gen/upward_k.py` holds the generic networks once, written as
functions of $k$ over an interface of operations, exactly as the probe's `py/upk.py` does. Run with a
tracing interface, each emits the straight-line listing of one size in the existing kernel format
(pair lines, lane 0 on the left; four registers of two lanes for four limbs, as
[the printers](upward-multi.md#the-printers) item 4 planned), plus the specials, the test and the
fix-up to the fallback, which are written once as templates in the same module. The expanded
listings, `gen/kernels/upward_*_4.kernel`, are committed, and a check of the CI expands them again
and compares (the rule the generated headers follow, D7). Each listing's header names its generic
origin (`source:` the module, the network and $k$), which the Rocq printer uses to emit the link
lemma below.

The alternative, a construct of the kernel language for loops over limbs, expanded by the parser,
was not chosen: it puts more code into the trusted generator (parser, interpreter, both printers),
and every size must be straight-line anyway (the probe: a loop over limbs at run time is not
competitive; the networks' shape changes with $k$).

Nothing else in the generator is new for four limbs: the operations of U1′, the rules, the
interpreter (which judges the listings on the emulated formats against the oracle), the claims
(`gen/claims_upward4.json`, in the form of `gen/claims_upward2.json`) and the Rocq printer
(`proofs/gen/Upward4Model.v`, `Upward4Statements.v`, `Upward4Audit.v`). The interpreter on the
expanded listings must agree with `upward_k.py`'s own evaluation on random and exhaustive cases (the
probe's `crosscheck.py` did this for its two models).

### Linking each size to the generic definitions

The real-model theorems are about the generic definitions (`add_k`, `mul_k`, `renorm`, the guarded
forms) over lists. The IEEE statements are about the generated model of each listing. The link, per
listing, is the two-limb recipe (`IeeeUpward2Glue.v`): the generated function equals a run of the
listing's instructions (`urunB`, by computation); the bridge `IeeeBridgeUp.v` carries that run to
the real one (`urunR`) where no value reaches $2^{e_{\max}}$; and the real run is **the generic
definition at $k = 4$**, by computation (`cbv`, then `reflexivity`). The probe measured the last step,
which dominates: 0.7 s at $k = 3$, about 100 s at $k = 4$ for the sum, and not finished in 15 minutes
at $k = 6$. Its cost follows the size of the term with every `let` inlined: $1.4\cdot10^{8}$ nodes for
the sum at $k = 4$, $1.6\cdot10^{7}$ for the repaired product (measured with the probe's tracer), so
the product's link should take about a tenth of the sum's; at $k = 5$ the sizes are $4.6\cdot10^{10}$
and $3.8\cdot10^{11}$, out of reach. **At $k = 4$ computation is enough** *(proposed)*: a few minutes
in all for the four-limb proofs, in the CI's proof job.

*(Chosen by the steps, on measurements of the four-limb proofs; the owner was informed on 2026-12-09
and may reverse it. Replaces the paragraph above.)*
Computation is not enough at $k = 4$: the generated model is far larger than the probe's term. The
listing of `upward_add_4` has 477 statements (the guard's two passes and its fallback, the specials,
both lanes), and its outputs with every `let` inlined have $10^{14}$ to $10^{15}$ nodes
(`upward_mul_4`: 1499 statements, $10^{15}$ nodes and more). Rocq's kernel compares two terms by
reducing them to weak head normal form, which substitutes every `let` (zeta), and its conversion
shares nothing, so any comparison that is not syntactic walks the inlined term: a proof that takes
the let-chain of `upward_add_4` apart one statement at a time costs, at each step, the remaining
chain inlined (on an AMD EPYC 7452: 17 s at Qed for a prefix of 160 statements, $2.7\cdot10^{4}$
nodes; the whole chain did not finish in 15 minutes). The four-limb model is therefore printed with
`ulet E (fun x => ...)` in place of `let x := E in ...` (`proofs/theories/Ulet.v`: `ulet a f` is
`f a` by definition, `ulet_let` states that it is the `let`, and `Upward4Audit.v` checks it by
reflexivity). The weak head normal form stops at a constant, so the chain is compared as written:
the walk (`UletWalk.v`), which turns the 477 statements of `upward_add_4` into named values with
their equations, takes about 25 s of tactics and 8 s at Qed, and `Upward4Model.v` compiles in about 15 s
instead of 11 minutes. The listings, the statements and every other generated file are unchanged.
The link to the generic definitions is then made block by block, on named values: each block of the
network (a two-sum, the cascade, a level, a pass of the renormalization, the test, the fallback)
applied to named values equals other named values, by the one-step equations of
`UpwardKRealUnfold.v`, and the generic theorems (`gadd_correct`, `safe_n_correct`) apply to the
folded result. The sums' statements of stage 1 do not use this link (they are proved directly:
[The sums](#the-sums-a-direct-argument-on-all-values)), nor do the products'
([The products](#the-products-the-sums-direct-argument)); it is kept for stage 2.

For a size above four, the scalable route is to compare programs, not terms: the network written once
over an interface that can also emit the bridge's instructions, `add_k_prog k m`, with a theorem,
once for every $k$, that running it on real numbers gives `add_k` (a simulation argument, one lemma per
instruction and one induction per combinator, nothing that computes on reals); then each size's link
is an equality of two instruction lists, checked in time linear in their length. Estimated 600 to 1000
lines, 2 to 3 agent-days (the probe); not needed for $k = 4$, and not planned until a larger size is.

### The bridge and the audit

`IeeeBridgeUp.v` is about instruction lists of any length: it applies to the four-limb listings
unchanged. The specials (the selects on $+\infty$, NaN and $\pm\Omega$), the test and the fix-ups are
the IEEE layer's part, as at two limbs: in range, the bridge gives the real model's values and the
generic theorems apply; out of range, short IEEE arguments through the selects. The audit is the
generated `Upward4Audit.v`: the assumptions of each kernel's theorem, which must be the four allowed
axioms (`proofs/audit/allowed_axioms.txt`, unchanged); no `Admitted`, `admit`, `Axiom` or `Parameter`.
The existing generated files do not change.

## The IEEE layer at four limbs

### Special values and overflow

As at two limbs ([The sum, two limbs](upward-multi.md#the-sum-two-limbs)): an empty operand gives NaN
heads, which propagate, and the specials give the later limbs zeros; a head $+\infty$ (an unbounded
operand, or an overflow upward) makes the bound $(+\infty, 0, 0, 0)$; a head that reaches $\pm\Omega$
gets zero later limbs; the fallback runs only on lanes whose head is finite and below $\Omega$. The
proofs follow `IeeeUpward2SumLane.v` (a lane on all values by the upward chain; in range, through the
bridge) and `IeeeUpward2SumMag.v` (operands within the statement's range give a real run below
$2^{e_{\max}}$), with four limbs.

### The sums: a direct argument on all values

*(Chosen by the steps, a departure of route from decision 14; the owner was informed on 2026-12-09
and may reverse it.
The claims are unchanged, and are now proved for every precision.)* The statements of the five
sums (`upward_add_4`, `upward_sub_4`, `upward_add_num_4`, `upward_width_4`, `upward_radius_4`) are
stage 1's I1 to I3 and I5′: a lane's result must be an upper expansion at least the exact bound, and
nothing is claimed about how close. They are proved in the IEEE model on all values, lane by lane,
from the IEEE operations directly, without the bridge, the generic real-model theorems or a
magnitude lemma:

- the blocks (`IeeeUpward4SumSteps.v`): a two-sum, the fast two-sum on the minimum and the maximum,
  the cascade of the heads and the sum rounded upward of the last level keep every value finite and
  the total at least the exact sum (rounding upward only moves it up), with their later terms at
  most zero; a pair that passes the test, $\mathrm{RU}(a + b) = a$ with $a > -\Omega$, is an upper
  pair; a two-sum whose sum is above $-\Omega$ leaves an upper pair (the last pair of the
  renormalization, and of the fallback); and the specials make an upper expansion of limbs that are
  finite, at most zero and upper pairs below a head above $-\Omega$, or zero them when the head
  reaches $\pm\Omega$;
- the lane (`IeeeUpward4SumLane.v`): the heads, the levels, the renormalization, the guard's two
  passes and its fallback, each a candidate with those properties, the guard's selects keeping one,
  then the specials; a head $+\infty$ or a NaN through the selects;
- the kernels (`IeeeUpward4SumWalk.v`, `IeeeUpward4Sum.v`): each listing walked (25 to 37 s, and
  8 to 22 s at Qed, per function on an AMD EPYC 7452), the lane lemma applied to the walked names,
  and the shared lemma of the four conclusions (`IeeeUpwardKFacts.v`). The difference is walked on
  its own: deciding `upward_sub_4` equal to `upward_add_4` on the lanes of $y$ exchanged by
  `reflexivity` did not finish in five minutes, the unifier unfolding `ulet` where the two heads
  differ.

The route of decision 14 proves these statements through the bridge on runs in range and the
generic `gadd_correct`, with a magnitude lemma per listing for the runs in range, as the two-limb
sums do with `IeeeUpward2SumMag.v`; that lemma needs a minimum precision (6 at two limbs), and the
bridge over one walked lane of `upward_add_4` (226 statements, 136 of them rounded) took 12 to 21
minutes on the same machine. The direct argument needs neither. The blocks are stated over values
or lists and do not depend on the number of limbs (`ts_w`, `fts_w`, `addn_block`, `casc_block`,
`test_pair`, `test2`, `ru_pairs`, `specials_k`); the chaining of a lane (`heads4`, the levels,
`renorm5`, `pass4`, `fallback4`, `back`), the lane lemmas and the walks are per listing, written from
the listing's statements by a script.

The link to the generic definitions is kept, audited (`proofs/audit/HandAudit.v`), for stage 2: a
lane of `upward_add_4`, `upward_sub_4` or `upward_add_num_4` read in the real model is the guarded
generic sum `gadd 3` (`add4_lane`, `sub4_lane`, `add_num4_lane` in `IeeeUpward4Glue.v`, the last for
later limbs of the format), the width its head and the radius that head times up(1/2), rounded up
(`width4_lane`, `radius4_lane`), with the bridge's step for each operation on finite operands
(`g_add` to `g_sel`). What stage 2 still needs to carry a bound proved on `gadd` to these kernels:
per listing, a magnitude lemma bounding every rounded value of a run below $2^{e_{\max}}$ from the
operands' range (with a minimum precision, about 6 as at two limbs), and the bridge applied to the
walked lane under it.

### The products' slow path

*(Chosen by the steps as this page recommended, open question 2: decision 9 carried to four limbs.)*
`upward_mul_special_4` is the one-limb product on the
heads, each bound padded with three zeros, for the cases the fast path does not take (an operand with
an infinite or NaN head, a leading product not below $\Omega$, the candidates of the case where both
operands contain zero not below $\Omega$). It is valid for every $k$: a head is at least its bound
(the later limbs are at most zero), so the heads form a canonical one-limb state containing the
operand; `upward_mul_1_correct` gives a canonical one-limb state containing every product; a head
padded with zeros is an upper expansion. One lemma for every $k$ (padding) on top of the one-limb
theorem; the listing writes `upward_mul_1`'s statements out, as `upward_mul_special_2` does.

The alternative asked about, the proved two-limb product `upward_mul_2` on the operands truncated to
two limbs (padded), is also sound (truncation gives a canonical two-limb state containing the
operand, `truncate`), but it gains nothing where the slow path is taken: in those cases (infinite
heads, overflow) the two-limb product takes its own slow path, which is this one-limb product. It
would add a call, a truncation lemma for states and a dependence on the two-limb product's proof.
Accepted as at two limbs: half-line operands and results that overflow get one-limb accuracy in their
finite bounds.

### The minimum precision of the products

*(Found by step G5b on 2026-12-10, after decision 22.)* **At precision 1, `upward_mul_4` and
`upward_sqr_4` are false**: their result is not a canonical state (I1). The smallest case found has
precision 1 and $e_{\max} = 5$, $\Omega = 16$ (the oracle's format `fp:1:-3:4`): $x = [-9/4, 1/8]$
and $y = [-9/8, -3/4]$. The lane of the upper bound multiplies the negated lower bounds,
$P = (4, -1, -\tfrac12, -\tfrac14)$ by $Q = (2, -\tfrac12, -\tfrac14, -\tfrac18)$. The leading
product $\mathrm{RU}(8) = 8$ is below $\Omega$, so the fast path is taken; but the sum $v$ of the
network's other terms is $16$, the head line $\mathrm{RU}(8 + v)$ overflows to $+\infty$, the later
limbs become $-\infty$ and NaN, the guard's passes give a NaN head, and the clamp, which zeroes the
later limbs of a head not below $\Omega$, outputs it. The square fails in the same way on
$x = [-9/8, -1/2]$, the lane of $(2, -\tfrac12, -\tfrac14, -\tfrac18)$ squared. Both cases are pinned in
`gen/tests/test_upward4.py` (`BelowMinimum`).

The mechanism. On the fast path only the leading product $p = \mathrm{RU}(p_0 q_0)$ is tested below
$\Omega$. In a lane whose product is at least 0 (both heads at least 0, every later limb at most 0)
the products of two later limbs $p_i q_j$, $i, j \ge 1$, are at least 0, and every operation of the
network rounds upward, so their sum, which enters $v$ and the head line $\mathrm{RU}(p + v)$, can be
far above the exact rest of the product (which is at most 0): at precision 1 one rounding upward can
double a value. The lane's other values are at most 0, or far below $\Omega$; an overflow downward
gives $-\Omega$, above the value, and does no harm; and a lane whose product is at most 0 has no
value above 0. `upward_mul_num_4` multiplies by $(\lvert t\rvert, 0, 0, 0)$, which has no product of
two later limbs: it keeps every precision.

**The minimum is $p_0 = 4$** (`min_precision`, decision 22) for `upward_mul_4` and `upward_sqr_4`,
which run the same network. The proof bounds $v$ from above by two facts: each later limb of a
canonical bound is at most $2^{1-p}$ times the limb before it in magnitude ($\lvert l\rvert <
\mathrm{ulp}(h)$ when $\mathrm{RU}(h + l) = h$), and a rounding upward of $t \ge 0$ is at most
$(1 + 2^{1-p})\,t + \eta$. With $p_0 q_0 \le p < \Omega$ and $e_{\max} > p$ they give $v$ below
about $0.56\,U$ from precision 4 on ($U = 2^{e_{\max}-p}$, the ulp of $\Omega$), so $p + v \le
\Omega$ and the head line is finite. At precisions 2 and 3 the same two facts give more than $U$, so
a proof there would need finer ones (the ulp of each limb rather than a ratio, each rounding followed
on its own, in the subnormal range one by one). Below $p_0$,
measured with the oracle's `--ignore-min-precision` (`BelowMinimum`): precision 1 is refuted;
precisions 2 and 3 are **not proved, and no violation was found in 16,382,044 cases**: at precision 2,
4,000,000 cases of `upward_mul_4` and 4,382,044 of `upward_sqr_4`; at precision 3, 4,000,000 of each
(half random canonical operands, half operands near overflow, in the formats of the smallest exponent
ranges, `BELOW_FORMATS`, and for the square every operand of the smallest format of precision 2). At
precision 1 the same run found 18,060 violations in 5,191,052 cases of the product and 106,529 in
5,120,024 of the square.

### The products: the sums' direct argument

*(Chosen by the steps, the same departure of route from decision 14 as
[the sums'](#the-sums-a-direct-argument-on-all-values); the owner was informed on 2026-12-09 and may
reverse it. The claims
are stage 1's, from the minimum precision above.)* The three products are proved in the IEEE model on
all values, `upward_mul_4` and `upward_sqr_4` from precision 4 and `upward_mul_num_4` at every
precision, lane by lane, from the IEEE operations directly:

- the blocks (`IeeeUpward4MulSteps.v`): a product rounded upward and its error (`fms`), whose sum is
  at least the exact product and whose error is at most zero; the chain of the lowest level, fused
  multiply-adds rounded upward; the two-sum on the operands ordered by magnitude (`tsa_block`) and
  the head line (`fhead_block`); the lexicographic maximum of two candidates (`lexmax4`: one of
  them, at least each in value); and the magnitudes: the ratio of the limbs of an upper expansion
  (`pair_ratio`) and the bound of the products of two later limbs in a lane whose product is at
  least zero (`plus_products`), the one place that needs precision 4;
- the lane (`IeeeUpward4MulLane.v`, `mul4_lane_full`): on finite operands $P$, $Q$ of one of two
  kinds, both heads at least zero (`plus_kind`) or every limb of $P$ at most zero and every limb of
  $Q$ at least zero (`minus_kind`, $Q$ the negation of an expansion), whose leading product passes
  the test, the products, the levels, the renormalization, the guard's passes and its fallback, its
  selects and the clamp give an upper expansion at least $PQ$; with the sums' blocks
  (`IeeeUpward4SumSteps.v`) and their chaining (`IeeeUpward4SumLane.v`: `cand`, `pass4`,
  `fallback4`);
- the kernel (`IeeeUpward4MulWalk.v`, `IeeeUpward4Mul.v`): the listing walked into its parts (the
  six lanes of the candidates $f$, $k$ and $h$ on the operands the sign tests select, the lexmax of
  $k$ and $h$ on each side, the slow path, the tests), then the case table: on the row of the heads'
  signs both lanes are of the two kinds and their exact products are the greatest corner and minus
  the least (`row_ok`; an operand both of whose heads test at most zero is $\{0\}$); where both
  operands contain zero in their interior, the four lanes of $k$ and $h$ are of the first kind and
  their lexmax is above the two corners of its side (`zz_corners`); otherwise the slow path's
  theorem. The four conclusions follow from the shared lemma (`upwardk_binary_facts`) with the exact
  range's bounds of the one-limb product (`IeeeInterval1.range_mul_lower`, `range_mul_upper`);
- the square (`IeeeUpward4SqrWalk.v`, `IeeeUpward4Sqr.v`), from precision 4: the listing walked into
  its parts (the lane of $M$ by $M$, $M$ the lexmax of the two bounds; the lane of $m$ by $-m$, $m$
  the lower bound negated where its head tests at most zero, else the upper bound where its head
  does, else zero; the slow path; the test). Where the test passes, both heads are finite (a head
  $+\infty$ is the greater one, the one the lexmax takes: `sqr_heads`); $M$ is one of the bounds and
  at least both in value, so its head is at least zero and its lane is of the first kind, above every
  $x^2$; the lane of $m$ is of the second kind, and minus it is below every $x^2$. The four
  conclusions follow from these two bounds (`unary_bounds`, the shared lemma's argument, which uses
  only these bounds of the range); otherwise the slow path's theorem on $x$ and $x$;
- the product by a number (`IeeeUpward4MulNumLane.v`, `IeeeUpward4MulNumWalk.v`,
  `IeeeUpward4MulNum.v`), at every precision: its lane multiplies a bound of $x$ by $\lvert t\rvert$
  (the bounds exchanged for $t < 0$); the limbs after the head of a bound are at most zero, so every
  value of the lane but the leading product is at most zero and the lane needs no lemma of
  magnitudes (`num4_lane_full`: the products, the levels, the renormalization with nothing above
  zero but the head, then the guard and the clamp as in `mul4_lane_full`). Where the test passes,
  both heads and $t$ are finite, the two lanes bound $xt$ above and below on all of $x$
  (`num_lanes`) and the four conclusions follow (`num_bounds`); otherwise the slow path's theorem on
  $x$ and $t$ padded to a state (`number_state_4`, as at two limbs).

Measured on the same machine: the walk of the 1499 statements of `upward_mul_4` takes 275 s and its
`Qed` 140 s (7 minutes and 5.6 GB for the file; the walk grows as the square of the length, the
sums' 477 statements take 25 to 37 s); the steps take 8 s, the lane 5 s, the kernel's theorem 3 s.
The square's walk takes 40 s and its theorem 2 s; the product by a number's lane takes 2 s, its walk
22 s and its theorem 1 s.
The lane's link to the real model is kept for stage 2, audited (`proofs/audit/HandAudit.v`): a lane
of the products read in the real model is the guarded generic product `gmul 2` of its operands
(`IeeeUpward4MulGlue.v`, `mul4_lane`), block by block with `UpwardKRealUnfold.v`.

### What is reused from two limbs

The operations and their properties (`IeeeUpwardOperations.v`, `IeeeUpwardMax.v`, `IeeeUpwardBits.v`,
with `max_nl_nan_ok` for the square, decision 10); the bridge and the upward chain; the one-limb
product's theorem (the slow path); the conversions' proof patterns (`IeeeUpward2Exact.v`); the
predicates' (`IeeeUpward2Predicates.v`); the case table's proof (`mul_table_by_eq`), whose case
analysis is on the heads' signs and does not depend on $k$; the lane lemmas' shape. What is new per
size is the glue of each listing and the lanes' proofs on all values, with four limbs.

## Every number of limbs

*(Steps G1 to G4b and G7a, 2026-12-10 and 2026-12-11.)* The kernels above are proved one size at a
time, on listings. The kernels of this section are proved **once for every number of limbs $k$**,
in the IEEE model on all values, as one theorem each about a list of limbs of any length.

**One description, printed twice.** `gen/kairn_gen/upward_generic.desc` writes the networks and the
interval kernels once, with their loops over the limbs kept, in a small subset of Rocq's language
(`gen/kairn_gen/glang.py`). The generator prints it as the Rocq model `proofs/gen/UpwardKModel.v`
(functions recursive in the number of limbs, on lists of limbs) and as a C++ template of the kernels
for any number of limbs $K \ge 2$, every loop unfolded by the compiler. From the same description
it prints the statements (`proofs/gen/UpwardKStatements.v`), the audit
(`proofs/gen/UpwardKAudit.v`) and the claims (`gen/claims_upward_k.json`;
`gen/kairn_gen/upward_generic_proofs.py`), so the theorem a kernel carries comes from the same text
as its code. `kairn-gen build` writes the Rocq files and the claims, and `kairn-gen check` compares
them. The template is `include/kairn/gen/upward_generic.hpp`, which `kairn-gen build` writes too
(`gen/kairn_gen/upward_generic_cpp.py`) and `kairn/upward_k.hpp` ships
([Any number of limbs](#any-number-of-limbs)); the experiment that wrote it records how
(`experiments/upward-generic/`, its `GENERATOR.md`).

### What is proved

| Kernel | Statement | Theorem | Proved for |
|---|---|---|---|
| sum `upward_add_k` | `upward_add_k_spec` | `IeeeUpwardKSum.upward_add_k_correct` | $k \ge 2$, every precision |
| difference `upward_sub_k` | `upward_sub_k_spec` | `IeeeUpwardKSum.upward_sub_k_correct` | $k \ge 2$, every precision |
| negation `upward_neg_k` | `upward_neg_k_spec` | `IeeeUpwardKExact.upward_neg_k_correct` | $k \ge 2$, every precision |
| sum with a number `upward_add_num_k` | `upward_add_num_k_spec` | `IeeeUpwardKSumNum.upward_add_num_k_correct` | $k \ge 2$, every precision |
| product `upward_mul_k` | `upward_mul_k_spec` | `IeeeUpwardKMul.upward_mul_k_correct` | $k \ge 3$ and $4(k-1)^2 \le 2^p$ |
| square `upward_sqr_k` | `upward_sqr_k_spec` | `IeeeUpwardKMul.upward_sqr_k_correct` | $k \ge 3$ and $4(k-1)^2 \le 2^p$ |
| product by a number `upward_mul_num_k` | `upward_mul_num_k_spec` | `IeeeUpwardKMul.upward_mul_num_k_correct` | $k \ge 3$ and $4(k-1)^2 \le 2^p$ |

Each statement is the four-limb statement of the same operation (stage 1 of
[Claims](#claims)) over two lists of one length $k$, with the lengths of the
result added: for canonical operands, the result has $k$ limbs in each bound, is canonical (I1),
empty exactly when an operand is (I2), contains every result on members (I3), and is bounded only
where the exact range is within $\Omega$ (I5′); the negation is exact. They are soundness claims
only, like the four-limb ones.

The products' condition, $4(k-1)^2 \le 2^p$ (`prec_min_mul` in `IeeeUpwardKMulLane.v`), lets the
proof bound the error of a lane's whole network at once; it holds in binary32 up to $k = 2049$ and
in binary64 up to $k = 47\,453\,133$. It is sufficient, not necessary: at $k = 4$ it asks for
precision 6, where the four-limb proof, which bounds each product on its own, asks for 4. A
minimum precision of at most 24 bits is acceptable to the owner: "i only plan to use float and
double". `upward_generic_proofs.proved(kernel, k, p)` and `max_k(kernel, p)` give the claims for a
size and a precision, the numbers `gen/claims_upward_k.json` records per format.

The audit (`proofs/gen/UpwardKAudit.v`) checks each theorem against its generated statement and
prints its assumptions (the four allowed axioms); it then applies each theorem to binary64 and
binary32 with $k$ left free, and each product's theorem at the numbers of limbs of the tests ($k$ =
3, 5, 6 and 8) at both formats and at $k = 2049$ at binary32, where Rocq computes the conditions
on $k$. The statement for every $k$ is the claim; the instances at fixed $k$ show that the
condition holds at the sizes the tests run and that the largest size the claims give for binary32
is the theorem's. The negative control `proofs/audit/UpwardKBoundary.v` writes the same term at
$k = 2050$, which Rocq must refuse.

### What is new to trust

The kernels of one size (one, two and four limbs) are listings: each statement of a listing is
printed once as a line of the Rocq model and once as a line of C++. The kernels of every size are
printed from a description with loops, as Rocq functions that recurse on the list of limbs and as a
C++ template whose recursions the compiler unfolds at a fixed $K$. The theorems are about the Rocq
functions. That the C++ at a given $K$ computes what they compute rests on three things, each checked
once for every kernel and every $K$, not once per kernel (the design note `GENERATOR.md`, section 2):

- **The constructs of the description language.** About twenty: definitions and recursion on a list
  or a number, sections with list variables, `let`, `match`, `if`, functions, tuples, the list
  functions (`map`, `fold_left`, `nth`, ...), the operations of the model. Each has one meaning in
  Rocq and one in C++, listed in one table: a recursion on a list is a chain of C++ functions at
  decreasing lengths, fixed by the types; an `if` on a comparison of floats computes both values
  and picks one per lane; a list function is a fixed expansion over the indices; each operation of
  the model is one function of the C++ policy, as for the per-size kernels.
- **The lane projection.** A kernel of the description computes on the two bounds of an interval at
  once (the upper bound's limbs and the negated lower bound's). In Rocq it is printed bound by
  bound, each operation on a pair once per bound; in C++ both bounds share a register and each
  operation computes both. They agree because every operation of the C++ policy treats its two lanes
  separately, the one fact about the policies the projection uses.
- **The lazy lowering.** In C++ a value of a kernel is computed where it is first used, on the
  path that uses it, so the slow paths (the guard's fallback, the products' special cases) run only
  when taken, as functions kept out of line (`@cold`) behind barriers. Rocq computes every value.
  The values have no side effects, so computing one later, or not at all where it is not used,
  changes no result.

And the fixed C++ part printed before the networks (the prelude): the policies of the operations,
the list helpers and the barriers, on every product and every sign change (rules U4′ and U8, as for
the per-size kernels). The generator's tests check the printed template against the generator's
listings run by its interpreter, bit for bit, at $K$ = 2 to 8, and at $K = 4$ against the shipped
four-limb kernels; they cover the sizes they run, and the table above covers every size.

### What is not proved

- **That the generic model at $k = 4$ computes what the shipped four-limb model computes.** Measured
  only: both models run inside Rocq on pseudo-random operands of a format of 4 bits agree on every
  state drawn (the sum with a number differs on 813 of 20 000 operands that are not states, where
  the four-limb listing leaves out the operations on its zero limbs), and the C++ template gives the
  shipped kernels' results bit for bit on the binary64 cases run. A proof would walk each listing as
  the four-limb proofs do; it is not planned, and the shipped kernels of two and four limbs keep
  their own proofs.
- **Any width bound for the generic product**, and for the generic sum in the IEEE model: the
  statements claim soundness only. The real-model bounds of [Stage 2](#stage-2-the-width-bound) are
  about the sum for every $k$ and the product at three and four limbs, and the latter is false for
  the generic product from six limbs.
- **The products at $k = 2$**: at two limbs the network ends with one fast two-sum, not the chain
  that makes the last pair normalized, and the proof does not cover it. The two-limb kernels have
  their own proofs.
- **`mul_special_k`, the product's slow path**, has no statement of its own: it is proved only as
  part of the product (`upward_mul_k_correct`).
- **The products below the precision condition.** No case failed at precision 2 up to $k = 8$ in the
  experiment's tests; at precision 1 the product and the square fail at $k = 4$, as the four-limb
  ones do.

## C++

### Forms and registers

*(Proposed.)* **Operators**: one register of two lanes per limb, $R_i = (u_i, n_i)$, four registers
for four limbs, in the forms of the two-limb type: SSE with FMA (`__m128d`), NEON, and two numbers.
Every operation of a network acts on the same limb index of both bounds, so the two lanes are the
interval's two bounds computed at once, as for one and two limbs. AVX2 does not change this. The two
ways of using its four lanes for one interval were considered and rejected:

- *one bound per register*, $(u_0, u_1, u_2, u_3)$: every step of the networks combines limbs of
  different indices (a level's terms, the carries, the renormalization's vector sums), so nearly
  every operation would need a permutation of lanes first, and the two bounds would no longer share
  their operations;
- *two limbs of both bounds per register*, $(u_i, n_i, u_j, n_j)$: the networks never apply the same
  operation to limbs $i$ and $j$ at the same step.

**Functions on arrays**: the packed printers, as at two limbs: in the AVX2 form one register holds one
limb of one bound of four elements, so an element-wise network runs on four elements at once with no
permutation; NEON and SSE two elements. The experimental arrays header does the same with its `V4`.

### Barriers

Rule U4′ as decided (decision 13), with `_4` for `_2`: no barrier in `upward_neg_4`, the predicates,
`upward_empty_4` and the exact conversions, none on the outputs of `upward_make_4`; U4's barriers on
every input and output of the kernels that round. Rule U8: a barrier on every product that feeds a sum
other than through `fma_ru` or `fms_ru`. At four limbs these are the leading product and the
products of levels 1 to $k - 2$ (each feeds a two-sum); the chain's first product feeds only fused
operations. `rules.contraction_products` counts the pairs on the expanded listings, as it does at two
limbs, and the object-code check verifies the absence of contraction under `-ffp-contract=fast`.

### The speed gate, and the experimental header meanwhile

The experimental header `kairn/experimental/upward4.hpp` (and `upward4_arrays.hpp`) stays as it is,
integer cold path included, until the step that lands `Interval<double, 4>`, which removes both with
no alias as step M8 removed the two-limb one (decision 19). *(Chosen by the steps as recommended,
open question 5:)* until then a
benchmark unit `x4g` (`bench/x4_gen.cpp`, as `bench/x2_gen.cpp` was) times each operation of the
experimental header and of the generated kernels on the same operands in the same run. The networks
differ (the generic sum has 9 more operations than `qadd_accurate`, the product 3 more than `qmul`,
and the fallbacks differ), so there is no comparison of bits; correctness is the tests' (below). **The
gate**: each entry within 5% of the header's time, the medians over the runs, on an Apple M3 Max and
an AMD EPYC 7452, with the protocol of [Measured](upward-multi.md#measured-step-m5); a miss is
reported with its times before the step lands, as for two limbs, whose misses decision 13 accepted;
the fallback's times are measured and reported, not gated. The
probe's timing (Apple M3 Max, its own harness, no specials) had the generic sum at 12.65 ns against
the header's 12.44 and its product before the repair (one case of the table, one operation fewer
than the repaired) at 12.58 against 12.28.

**As printed (step G4).** *(Chosen by the steps.)* Every guard of the sums and products
([The fallback](#the-fallback)) is a branch, its fast path `[[likely]]` and its other arm the call of
the fallback; the fallbacks of every guard are one listing up to names, so the header has one cold
function, `upward_fallback_4_cold`, never inlined, that every guarded kernel calls. The array forms
assume each guard passes, and the product's fast path too, and take a pack in which one fails again
element by element through the one-register form; a pack in which an element has both operands
containing zero is therefore taken element by element, where the experimental arrays header computes
the two candidates packed. The products and the square keep the case splits of two limbs
(`upward2_cpp.BRANCHED`): printed with every select a blend instead, the product took 20.6 ns
against 14.9 and the product around zero 53 against 33 on the Apple M3 Max (the square no
different). The benchmark unit is `bench/x4_gen.cpp`, backends `x4g` (the operators: the loops,
chains, determinant and Horner of the benchmark of 1, 2 and 4 limbs) and `x4ga` (the functions on
arrays), each function checked before it is timed.

**First timings (step G4, 2026-12-09; no gate yet).** The generated kernel's median over the
header's, `kairn-bench-up-LEVEL --reps 31 --filter x4g`, at `-O2` and `-O3`: on an Apple M3 Max
with Apple clang 21 (NEON), two runs each, not pinned, one-minute load average 1.7 to 3.1; on an AMD
EPYC 7452 with GCC 13 and Clang 18 (SSE2 with FMA, arrays AVX2), three runs each, pinned to one
logical CPU of a shared machine whose one-minute load average was 33 to 35. Below 1 the generated
kernel is the faster.

| Entry | M3, Apple clang 21 | EPYC, GCC 13 | EPYC, Clang 18 |
|---|---|---|---|
| `tp/add`, `tp/sub` | 1.13-1.15 | 0.92-0.94 | 0.87-0.93 |
| `sum/add` (chain) | 1.02-1.09 | 0.93-0.95 | 0.94-0.96 |
| `tp/mul`, `mulpos`, `mulrand` | 1.13-1.21 | 1.05-1.17 | 1.05-1.10 |
| `tp/mulzero` | 1.28-1.31 | 1.37 | 1.14-1.15 |
| `tp/sqr`, `sqrrand` | 1.68-2.14 | 1.48-1.67 | 1.49-1.72 |
| `prod/mul`, `prod/mulrand` (chains) | 1.72-1.73 | 1.13-1.25 | 1.16-1.24 |
| `tp/det3pt` | 1.22 | 1.01 | 1.03-1.04 |
| `tp/horner_pt`, `horner_i` | 1.29-1.41 | 1.08-1.09 | 1.10 |
| arrays `add`, `sub` | 0.96-1.07 | 0.73-0.74 | 0.76-0.85 |
| arrays `mul` | 1.24-1.26 | 1.05-1.07 | 0.75-1.21 (noisy) |

The sums meet the gate's 5% on the EPYC and miss it on the M3 (their arrays meet it on both). The
products one at a time miss it on both machines (ratios 1.05 to 1.37), the square the most (1.48 to
2.14): it is `mul_k`'s whole network (22 products where the header's `qsqr` has 14: the later,
optional step of [The other kernels](#the-other-kernels)). The chains of products on the M3 (1.72)
are the largest miss after the square; why is not analyzed yet. The fast path of the sum calls the fallback with no
spill around the call (the disassembly of the NEON sum, Apple clang `-O2`: the registers are saved
in the cold arm only), so its cost on the M3 is the network's and the test's, not the call's.

**The gate (step G6, 2026-12-10).** Run on the library type, its generated kernels and the
experimental header in the same program at commit `01555f8a`, before the header was removed: the
tables, the protocol and the cause of each miss are on the benchmark page
([Four limbs](../results/bench-upward.md#four-limbs)). In short: the type's time over its
generated kernel's is 0.96 to 1.02, so every miss is the listing's; 67 of the 102 cells miss the
gate's 5%; the square takes 1.64 to 2.09 times the header's (`mul_k`'s 22 product operations
against the header's dedicated square's 14, the later step of [The other kernels](#the-other-kernels));
the products and their chains miss on both machines, which the benchmark page traces, *argued* from
a model of latencies and not measured, to the product's critical path, a chain of nine fused
operations followed by a serial sum of the level, against the header's shorter one; the sums meet
the gate on the AMD EPYC (0.89 to 0.96) and miss it on the M3 (1.14), a cause not established. The
misses are reported, not accepted by any decision yet.

## Interface, tests, CI, documentation, benchmarks

- **Names** (decision 6): `kairn::upward::Interval<double, 4>` and `kairn::upward::View<double, 4>`
  in `<kairn/upward4.hpp>`, including `<kairn/upward2.hpp>`; a partial specialization for `double`,
  as two limbs; the operations of the experimental type with the same names, its conversions as
  explicit constructors; `kairn::upward::self_test()` checks the four-limb kernels in a file that
  includes the header. MSVC refused, clang-cl untested, as two limbs. *(2026-12-10, version 0.8.0:
  `Interval<float, 4>` and `View<float, 4>` are public too, the same interface. The `float`
  instances needed no new proof: the statements are for every format from the kernel's minimum
  precision on, and the product's and the square's minimum precision 4, the only ones above 1, is
  below binary32's 24; the audit applies each theorem to binary32 as to binary64. The generated
  kernels have their `float` forms, the same listings, the fallback's included, tested as those of
  `double`.)*
- **Tests**: the generator's suite on the expanded listings (the interpreter judged by the oracle on
  precisions 3 to 8, every claim); `crosscheck.compiled.upward4` (the compiled runners bit for bit
  the interpreter's in every form); the exact checks of the experiment's classes
  (`experiments/upward4/tests/check.cpp`'s 20 classes) as `tests/api/upward4/`, with deep
  cancellations that reach the fallback's passes and its two-limb path, and near-$\Omega$ operands;
  the compositions of U4′ and U8 (as `gen/tests/upward2_compositions.inc`) and the object-code check
  (`objcode.py --upward4`).
- **CI**: the same jobs as two limbs, plus the freshness of the expanded listings; the proof job
  gains the four-limb files (as built: no link by computation; the walks of the listings, the
  product's about seven minutes, [The products](#the-products-the-sums-direct-argument)).
- **Documentation**: the reference pages from `gen/claims_upward4.json` (`docs/tools/reference.py`), a
  section "Four limbs" in the concept page `docs/concepts/upward.md`, the proofs page, the
  experimental page (the header removed), the README's milestone list, the decisions log, the version.
- **Benchmarks**: the benchmark's backend `x4` times the library type after the experimental header
  is removed; the results in `docs/developer/results/bench-upward.md` ("Four limbs"), against the
  times recorded for the experimental header.

## Work breakdown

Steps sized for one agent each; an estimate in agent-days (one agent's run from brief to landed
branch; a guess calibrated on the two-limb steps and the probe, not a measurement). File owners: a step
owns the files it creates; files that several steps append to (`proofs/_CoqProject`,
`proofs/audit/HandAudit.v`, `proofs/Makefile`, `mkdocs.yml`) take one contiguous block per step.

| Step | Inputs | Delivers (files owned) | Gate | After / beside | Estimate | Risk |
|---|---|---|---|---|---|---|
| **G1. Rulings** | this page | the open questions answered; the decisions log (done on 2026-12-09: decisions 16 to 19, the other three settled as recommended) | none | — | below 1 | none |
| **G2. Generic real model, soundness** | the probe's `rocq/`, `py/mulfix.py` | `proofs/theories/UpwardKReal.v` (the blocks, `add_k`, the repaired `mul_k`, `renorm`, the test, the guarded forms, `lexmax`), `UpwardKRealSum.v`, `UpwardKRealMul.v`, `UpwardKRealInvariant.v`, `UpwardKRealGuard.v`, `UpwardKRealInstances.v`: upper bound, format, later limbs, last pair, guarded results for every $k$; `add_k 2 0 = add_r` by computation and `mul_k 2 = pair_mul` (a commutativity rewrite) | built by the CI's proof job; the audit's axioms; the two identities | G1 | 3 | low (the sum is the probe's; the product's proofs are the same shape) |
| **G3. Generator: generic networks, four-limb listings** | G1, the probe's `py/upk.py` | `gen/kairn_gen/upward_k.py`; `gen/kernels/upward_*_4.kernel` (21); `gen/claims_upward4.json` (stage 1); the generated `proofs/gen/Upward4Model.v`, `Upward4Statements.v`, `Upward4Audit.v`; the freshness check; the vocabulary `IeeeUpwardVocabularyK.v` | the generator's suite; the interpreter on precisions 3 to 8 judged by the oracle with no violation; the listings equal the module's evaluation; existing generated files byte for byte unchanged | G1; beside G2 | 3 | medium: the case table and the specials at four limbs |
| **G4. C++ printers for four limbs** | G3 | `include/kairn/gen/upward4.hpp`; the printers' four-register forms; the compositions and object-code checks | the compiled runners bit for bit the interpreter's in every form; no contraction | G3 | 2 | medium: register pressure (eight limbs per operand) |
| **G5a. IEEE proofs: sums, conversions, predicates** | G2, G3 | `IeeeUpwardKFacts.v` (states over lists), `IeeeUpward4Glue.v`, `IeeeUpward4Sum.v` (and its lane and magnitude files), `IeeeUpward4Exact.v`, `IeeeUpward4Predicates.v`: 17 kernels | `ieee_status: proved`, the audit | G2, G3; beside G5b | 3 | medium: the link's time by computation |
| **G5b. IEEE proofs: products** | G2, G3, G5a's facts | `IeeeUpward4MulSpecial.v`, `IeeeUpward4Mul.v` (and its lane file), `IeeeUpward4MulNum.v`, `IeeeUpward4Sqr.v`: 4 kernels | as G5a | G2, G3; beside G5a | 3 | medium: the case where both contain zero |
| **G6. Library type and tests** | G4 (and G5 before landing) | `include/kairn/upward4.hpp`, the tests, the CI; the experimental four-limb header and its arrays header removed; the speed gate's runs | every workflow green; the gate's times on both machines | G4, G5 | 2 | low |
| **G7. Documentation and benchmarks** | G6 | reference pages, concept, proofs page, README milestones, decisions log, version; benchmarks | `mkdocs build --strict`, the reference check | G6 | 1 | low |
| **W1. L-passes and the magnitude invariant** | G2 | `UpwardKRealPasses.v`: $N_k$ passes suffice (or the $N'_k$ proved); the magnitude of each level of the networks' terms | proved, audited | G2; beside G3 to G5 (a probe that lands after stage 1) | 3 to 5 | **high** |
| **W2. Width bound of the sum, generic** | W1 | `UpwardKRealSumExcess.v`: $A_k$, $B_k$ for every $k$ | proved; the constants within the expected ones | W1; beside W3 | 4 to 6 | **high** |
| **W3. Width bound of the product, generic** | W1 | `UpwardKRealMulExcess.v` | as W2 | W1; beside W2 | 4 to 6 | **high** |
| **W4. Stage-2 statements** | W2, W3, G5 | the claims with I4′ and the width's; the fast-path lemmas (in range no product takes its slow path, no result reaches the fallback's last resort); the IEEE in-range lemmas; the reference pages | as G5 | W2, W3, G5 | 2 to 3 | medium |

**Status on 2026-12-10.** Done: G1 to G7 (stage 1, version 0.7.0), W1 (the passes proved exact
and enough under `P_hyp`; the claim relative to the result refuted), P1 (`P_hyp` proved for the
sum, an added step), W2 (the sum's mixed bound, decision 21, in the real model), W3 at $k = 3$ and
4 only (the product's bound under the condition on the limbs, decisions 23 and 24, in the real model:
`UpwardKRealMulExcess.v`, `UpwardKRealMulExcess3.v`, `UpwardKRealMulExcess4.v`,
`UpwardKRealMulExcessLimbs.v`). W3 is not generic: the bound is false for the generic product from
$k = 6$, and $k = 5$ is neither proved nor refuted; the proof is the per-size fallback's W3′ in
effect, on the generic definitions instantiated at 3 and 4. Not done: W4 (the stage-2 statements;
the product's theorems are not yet linked to the case table). G5a and G5b proved their kernels by a
direct argument in the IEEE model, not through the link this table names
([The sums](#the-sums-a-direct-argument-on-all-values)).

**Parallel work, at most four agents.** First G2, G3 and W1 (W1 is the largest risk, so it starts
first, as a probe of its own whose results land after stage 1, as the steps settled [open question 3](#open-questions)).
Then G4, G5a, G5b beside W1. Then G6 beside W2 and W3; then G7 and W4. **Totals**: stage 1 (G1 to
G7) about 17 agent-days; stage 2 (W1 to W4) 13 to 20.

**The fallback for the width bound: prove it per size.** If W1 or W2 runs past one and a half times
its estimate, or if its induction needs an invariant that the exhaustive runs refute, the width bound
is proved for $k = 4$ only, on the fixed listings, with the generic soundness kept: steps W2′ (the
sum at $k = 4$, 3 to 4) and W3′ (the product at $k = 4$, 3 to 4), the shape of the two-limb proofs
with more levels, two passes being a fixed shape for L-passes. The generic definitions stay the
networks of every size and the oracle of the tests.

## Risks

In order, largest first:

1. **The generic width bound, with L-passes** (W1 to W3; L-passes and the sum's mixed bound proved,
   the claim relative to the result refuted; the product's bound proved at $k = 3$ and 4 under a
   condition on the limbs, and false for the generic product from $k = 6$,
   [Stage 2](#stage-2-the-width-bound)). No generic width bound for expansions
   exists under any rounding in the literature (the probe's survey; BJMP17 proves a generic
   renormalization under rounding to nearest only). Mitigation: W1 first, beside stage 1; the
   per-size fallback above; the sum's claim relative to the operands if the cancellation argument
   fails; more passes if only $N'_k > k - 2$ can be proved.
2. **The link by computation at $k = 4$** (G5): the real side measured (about 100 s for the sum); the
   IEEE side of the recipe not measured, likely the same growth. Mitigation: the product's term is a
   tenth of the sum's; if the sum's link exceeds about 10 minutes, `add_k_prog` for the sum (2 to 3).
   *(It happened: the link by computation was infeasible; the steps printed the model with `ulet`
   and proved stage 1 directly, [Linking each size](#linking-each-size-to-the-generic-definitions).)*
3. **The case table at four limbs** (G3, G5b): the case where both operands contain zero computes two
   candidates and their `lexmax`; `lexmax_value` is generic, the rest per size.
4. **Speed** (G4, G6): the generic networks have 9 (sum) and 3 (product) more operations than the
   header's; the test of $k - 2$ pairs is two sums and comparisons more than the header's test per
   lane; register pressure with four registers per bound. The gate reports.

## Open questions

Each is self-contained; the options, a recommendation and what follows. **All seven are answered
(2026-12-09)**: questions 1, 4, 6 and 7 by the owner (decisions 16, 19, 17 and 18), each as
recommended; questions 2, 3 and 5 were not put to the owner and are settled by the steps as
recommended ([Decisions](#decisions)).

1. **How many renormalization passes the four-limb fallback makes.** *Answered: (a), decision 16.* When a result fails the test of
   the invariant (rare, but most deep cancellations), the fallback renormalizes it again and, if it
   still fails, rounds it to two limbs, which is always canonical but keeps only two limbs' accuracy.
   Decision 5 chose one pass (F-A).
   Soundness holds either way (proved for any number of passes).
   - (a) **Two passes at four limbs, $k - 2$ in general** *(recommended)*. Every result in the
     exhaustive runs and in the binary64 samples was canonical after $k - 2$ passes, so the two-limb
     rounding is never reached in practice. The extra pass is on the cold path: no cost where the
     test passes. It lets one generic lemma (L-passes) carry the width bound for every $k$.
     Consequence: a departure from decision 5's "renormalize once", on the cold path only.
   - (b) One pass at four limbs, as decided. At $k = 4$ it gives the same results as (a) in every
     measurement: the 1 405 082 exhaustive cases that needed a second pass had values that fit in two
     limbs, so their two-limb rounding was exact. But no argument shows that this always holds, so
     the width bound at $k = 4$ would need a proof of its own for that case (a lemma specific to
     four limbs, not obviously easier than L-passes), and the rule does not carry to five limbs or more, where one pass and the two-limb
     rounding lose all but two limbs.
2. **The products' slow path at four limbs** (special values, a leading product at or above
   $\Omega$). *Settled: (a), chosen by the steps as recommended, not put to the owner.*
   - (a) **The one-limb product on the first limbs, padded with three zeros** *(recommended)*:
     decision 9 carried to four limbs. One proved theorem (the one-limb product's) and one generic
     padding lemma. Consequence: half-line operands and results that overflow get one-limb accuracy
     in their finite bounds, as at two limbs.
   - (b) The proved two-limb product on the operands truncated to two limbs. Also sound, but no more
     accurate where it is used, because the two-limb product itself falls back to the one-limb
     product in exactly those cases; it adds a call and a truncation lemma.
3. **When the width-bound work starts.** Decision 2 puts the four-limb width bound after soundness.
   *Settled: (a), chosen by the steps as recommended, not put to the owner.*
   - (a) **Start its first step (L-passes, W1) as a probe beside stage 1, landing nothing before
     stage 1** *(recommended)*: it is the largest risk and its outcome can change the listing (the
     number of passes), which is cheaper to change before the listings are proved. Consequence: one
     of the four agents works on it from the start; stage 1 is not delayed.
   - (b) Start it after stage 1 lands. Consequence: a change of the number of passes, if needed,
     reopens the listings and the stage-1 proofs that mention it.
4. **The experimental four-limb header when the proved type lands.** *Answered: (a), decision 19.*
   - (a) **Removed in the version that lands `Interval<double, 4>`, with no alias** *(recommended)*,
     as decision 7 did for two limbs. A program that includes it moves to `<kairn/upward4.hpp>`; the
     release notes say so.
   - (b) Kept one more version beside the proved type. Consequence: two four-limb types in the
     library for a version, and the experimental one's integer cold path kept and tested.
5. **The speed gate for four limbs.** *Settled: (a), chosen by the steps as recommended, not put to
   the owner.*
   - (a) **Within 5% of the experimental header per entry, misses reported before landing**
     *(recommended)*, as for two limbs (decision 13 accepted that round's misses). The generic sum has
     9 more operations than the header's (127 against 118), so a miss of a few percent on the sum is
     likely and will be reported.
   - (b) A wider margin for four limbs (10%), set now. Consequence: fewer reports; a real regression of
     up to 10% passes silently.
6. **The arrays' product at four limbs.** *Answered: (a), decision 17.*
   - (a) **Element by element through the operator's listing, packed** *(recommended)*: one product
     kernel to prove, and the experimental four-limb arrays header already computes each element by
     the case table. Consequence: no `sel2` form; its speed against the experimental arrays header is
     measured by the gate.
   - (b) A `sel2` form as at two limbs (two candidates per bound chosen by masks). Consequence: one
     more kernel to prove; the two-limb `sel2` listing had a fault near $\Omega$ (decision 12).
7. **How loose the four-limb width constants may be.** *Answered: (a), decision 18.*
   - (a) **The constants the generic proof gives, expected near $2^9u^4$ (sum) and $2^{10}u^4$
     (product)** *(recommended)*: at most $2^{-202}$ relative, about 160 and 16 times what was
     measured. Consequence: ten of the 212 bits are not claimed; a later step can sharpen them per size
     without changing the code.
   - (b) Sharper constants, proved per size at $k = 4$ (a sharper analysis of the last levels).
     Consequence: two to four agent-days more, and the generic theorems no longer give the four-limb
     claim.

   *(Since, 2026-12-10: the product has no generic constant, its bound being false for the generic
   product from $k = 6$; step W3 proved $A_3 = 768$ and $A_4 = 10752$ at $k = 3$ and 4, about 85
   times the lower bound 127 at four limbs ([Stage 2](#stage-2-the-width-bound)).)*

## Any number of limbs

The owner's decisions 25 to 28 of 2026-12-10 ([Decisions](#decisions)) extend the round-up interval
to any number of limbs: proved for every $k$, the code generated from the same description as the
proofs' model, nothing unproved shipped (25); `Interval<T, K>` for any $K \ge 2$ at compile time,
two and four limbs unchanged and every other `K` over the generic code (26); containment only for
the generic product (27); a first version of the sums, products and squares, the operations with a
number and the functions on arrays, in `float` and `double` (28). The kernels, their description,
their proofs and what is new to trust are in [Every number of limbs](#every-number-of-limbs); the
experiment that wrote the printers, `experiments/upward-generic/`, records their checks and
measurements in its
[GENERATOR.md](https://github.com/danielepanozzo/kairn/blob/main/experiments/upward-generic/GENERATOR.md).
This section is the library's C++ and type built on them (step G5). Labels as above:
*machine-checked*, *measured*, *argued*.

### The C++ template

`include/kairn/gen/upward_generic.hpp` is printed from `gen/kairn_gen/upward_generic.desc` by
`gen/kairn_gen/upward_generic_cpp.py` (with `glang_cpp.py`), written by `kairn-gen build` and
compared by `kairn-gen check` as the per-size generated headers are: the fixed prelude
(`gen/kairn_gen/upward_generic_prelude.hpp`: the policies of operations, the compile-time lists,
the barriers), then the networks and `Kernels<Ops, K>`, every loop of the description expanded at
compile time, no `for`, no unroll pragma, and no kernel with a loop at any `K` in the object code.
Everything that computes is in an unnamed namespace, of internal linkage, as in the other generated
headers. What it asks to trust beyond the per-size headers, the constructs of the description
language, the lane projection, the lazy lowering and the prelude, is listed in
[What is new to trust](#what-is-new-to-trust), and GENERATOR.md, section 2, has the tables of
constructs and operations.

Its namespace `bounds` says, for each kernel with a statement, `T` and `K`, whether the statement is
proved there: `bounds::upward_add_k<T, K>::proved` and the others, printed from
`upward_generic_proofs.proved` and `max_k` (the claims of `gen/claims_upward_k.json`), and
`bounds::max_limbs<T>`, the largest `K` of the products' condition ($K \le 2049$ for `float`,
$K \le 47\,453\,133$ for `double`). `mul_special`, the product's slow path, is an entry of the
template with no statement of its own and no status: no operation of the type calls it but through
the product.

**The product barrier.** The printed C++ puts an opaque barrier on every product, so that no
product is contracted into a sum (rule U8 asks it of the products that feed a sum other than
through a fused operation; every product is a superset that the printer can keep without knowing
where a product goes). The object-code check confirms it under every contraction setting, at three
to eight limbs and `-O0` to `-O3`, with four compilers; without the barrier GCC contracts the
square's products in the form of two numbers. A narrower set would gain at most 10% to 20% on the
product at six limbs and more with Apple clang, nothing measurable with GCC: one rule is kept on
every compiler. **This is a choice of the work, not the owner's decision** (GENERATOR.md, "The
product barrier").

**Compile time.** Each function of the networks is a template whose recursive calls are other
instantiations, so a kernel at `K` is a tree of small functions that must all be inlined into it.
GCC expands each intermediate instantiation on its own; the template therefore prints the networks
twice, forced inline (`always_inline`) and plain (`inline`), and its kernels from
`KAIRN_UPWARD_FLATTEN_FROM` limbs on are the plain copy's, each flattened into one function (5 with
GCC, never with Clang, which compiles the forced copy at every `K` in seconds); every argument and
every name of a value is bound by reference, and the rest of a list in a `match` is a view of it,
not a copy. The values are the same either way, and the tests run both copies.

### The type

`kairn/upward_k.hpp`, opt-in, includes `kairn/upward4.hpp` and declares `Interval<T, K>` and
`View<T, K>` for `T` `float` or `double` and `K` = 3 or `K >= 5`, partial specializations of the
templates of `kairn/upward.hpp` whose primary template refuses every `K` but 1, 2 and 4 with a
message that names the header to include. **`K = 2` and `K = 4` are the classes of
`kairn/upward2.hpp` and `kairn/upward4.hpp`, unchanged**: the header adds no code to them and
`kairn/upward.hpp` changes by comments, a message and one call of its self-check to a check that does
nothing unless `kairn/upward_k.hpp` is included.

The type is that of four limbs at `K` limbs: the same storage (two upper expansions of `K` limbs,
interleaved), the same canonical states, constructors, members, operators, scopes, options, checks
in a checked build, refusals and `self_test()` conventions ([concept](../../concepts/upward.md#any-number-of-limbs)).
Each operation that rounds calls one generic kernel, `Kernels<O, K>` with `O` the form that
`KAIRN_UPWARD_FORM` chooses (`RegOps` for `double` and `RegOpsF` for `float` in a register of two
lanes, on x86-64 with FMA and on AArch64, or `NumbersOps`, two numbers, elsewhere), and compiles
without the marker `kairn::unverified` only where that kernel's `proved` is true at `T` and `K`.

**Which `K`.** Two compile-time limits, each a `static_assert` with a message that names it:

- `K <= KAIRN_UPWARD_MAX_LIMBS`, 8 by default (the owner's decision 29 of 2026-12-11), which a
  program may raise (the same in every file): compile time, memory and code size grow fast with `K`
  ([below](#the-cap-on-k)), and eight limbs are the most that the tests and the measurements cover;
- `K <= bounds::max_limbs<T>`, the products' precision condition, $4(K-1)^2 \le 2^p$, which only a
  program that raises the cap past 2049 with `float` meets.

**What is not a kernel, argued.** The members and conversions compute only exact operations, and
are argued here, not machine-checked; the exact checks test each of them on every class of
operands:

- *The heads.* In a canonical state each lane's first limb is the rounding upward of the lane's
  bound: the later limbs of a canonical state are each at most half an ulp of the limb before and at
  most zero in sum, so the first limb is the least number of the format at or above the bound (the
  chain argument of four limbs). The pair of heads is therefore the one-limb interval that rounds
  the bounds outward, and `lower()`, `upper()`, `is_empty()`, `is_finite()`,
  `certainly_positive()`, `certainly_negative()` and `contains_zero()` are the one-limb kernels on
  it, as at four limbs.
- *To more limbs*, `Interval<T, K>(y)` of `J < K` limbs: each lane's `J` limbs followed by `K - J`
  zeros, the same values, and a canonical state of `K` limbs (the conditions on limbs after the last
  nonzero one are those that zero limbs meet). Exact.
- *To fewer limbs*, `Interval<T, J>(x)`: each lane's first `J` limbs. The later limbs of a canonical
  state are at most zero in sum, so dropping them can only raise each lane's value: the result
  encloses the operand. And since each limb is the rounding upward of what the limbs before it
  leave of the bound, the first `J` limbs are the `J`-limb expansion of the bound rounded upward
  limb by limb, the tightest interval of `J` limbs around the operand, which is what the checks
  compare with.
- *The default type*: `from_interval<K>(d)` is the four-limb conversion followed by a move to `K`
  limbs; `to_interval(x)` the two-limb conversion of the first two limbs.

**Functions on arrays** (decision 28). `kairn::upward::add`, `sub` and `mul` on views
`View<T, K>(u, n, count)` run the operator's kernel element by element, in a loop of their own
inside their own scope, each element's result the operator's bit for bit; no SIMD form. A SIMD form
later, as two and four limbs have, needs a policy whose value is a register of upper limbs and one
of negated lower limbs of several elements, and a second lowering of a kernel's branches: the fast
path computed for every element and the scalar kernel run per element when an element's guard
fails (GENERATOR.md, section 7); nothing new in Rocq (a map of the scalar kernel). *Argued*: a few
days of work for the printer and its tests, for about the gain of four limbs' arrays over its
operators, which [Measured](#measured) gives: a function on arrays of four limbs takes 0.17 to 0.41
of a loop of its operators on the AMD EPYC and 0.49 to 1.0 on the M3.

### The cap on `K`

*Measured*: one file with the type's seven operations and its product on arrays, each in a function
never inlined, for `double` (`float` within a few percent), compiled at `-O2 -frounding-math`
(`-mfma` on x86-64); the time, the compiler's peak memory and the object's code. The AMD EPYC 7452
is shared (its times rough, to some 30%):

| `K` | Apple clang 21, Apple M3 Max | GCC 13, AMD EPYC 7452 | Clang 18, AMD EPYC 7452 |
|---|---|---|---|
| 3 | 0.8 s, 0.19 GB, 14 kB | 4.1 s, 0.39 GB, 16 kB | 4.8 s, 0.20 GB, 16 kB |
| 5 | 1.0 s, 0.20 GB, 28 kB | 5.7 s, 0.40 GB, 31 kB | 8.2 s, 0.23 GB, 35 kB |
| 8 | 2.0 s, 0.32 GB, 93 kB | 18 s, 0.50 GB, 90 kB | 24 s, 0.65 GB, 112 kB |
| 12, the cap raised | 8.4 s, 0.92 GB, 325 kB | 145 s, 1.1 GB, 301 kB | 124 s, 3.8 GB, 347 kB |
| 16, the cap raised | 33 s, 3.0 GB, 799 kB | 1577 s, 5.2 GB, 642 kB | 683 s, 17.5 GB, 948 kB |
| 24, the cap raised | 330 s, 21 GB, 2.9 MB | not measured | refused |
| 32, the cap raised | refused | refused | refused |

The code grows as about $K^3$ (from 8 to 16 limbs 7 times with GCC, 8 to 9 with the two Clangs),
the compile time and the memory faster. Under their default limits of
instantiation the compilers refuse some `K` whatever the cap: Clang 18 from `K = 23` ("instantiating
fold expression with 275 arguments exceeded expression nesting limit of 256", `-fbracket-depth`),
GCC 13 from `K = 27` (template instantiation depth 900, `-ftemplate-depth`), Apple clang at
`K = 32` (depth 1024); GCC compiles `K = 26` under `-fsyntax-only`, Clang 18 `K = 22`.

**The default cap is 8, the owner's decision 29 of 2026-12-11** ([Decisions](#decisions)). The work
had proposed 16, where one file with every operation of the type compiles in half a minute with
Apple clang and in 11 to 26 minutes, with 5 to 17 GB, with GCC 13 and Clang 18 on the shared Linux
machine. At 8 the same file compiles in 2 seconds with Apple clang and 18 to 24 with GCC 13 and
Clang 18, with under 0.7 GB; eight limbs are 424 bits of `double` (some 127 decimal digits) and
192 of `float`, and the most that the tests and the measurements cover. A program that needs more
defines `KAIRN_UPWARD_MAX_LIMBS` (the same in every file) and, past 22, raises the compiler's
limits, which a cap above 22 could not spare it: Clang 18 refuses those numbers of limbs anyway. A
file that uses one or two operations at a given `K` compiles only those: the table is the cost of
all of them.

### Tests

[Testing](../testing.md#any-number-of-limbs) lists them; each is split by `K` (three, five, six and
eight limbs in the quick tier), so that a CTest test stays within its timeout on a hosted runner:

- *Machine-checked against the interpreter*: the template compiled at two to eight limbs in the four
  forms of the hardware and over emulated small formats, bit for bit against the interpreter's run
  of the networks traced at that `K` (the generator's tests), and the kernels as the type compiles
  them, with each build's compiler and options (`crosscheck.compiled.upward_k.K*`).
- *The object code*: the seven kernels under `-ffp-contract=off`, `on` and `fast`, the counts of
  fused multiply-adds, products, sums and negated products of each function equal
  (`objcode.upward_k.K3` and `.K5`; three to eight limbs at `-O0` to `-O3` in the full tier, the
  only one at six and eight limbs since version 0.10.0, for the time of the hosted jobs). The experiment's
  `contraction.py` and its differential tests became these.
- *Exact checks of the type*: `tests/api/upward_k/check.cpp`, the four-limb checks ported to any
  `K`, every operation, member, conversion and function on arrays, in exact integer arithmetic, on
  twenty-two classes of random operands and every pair of a list of special values, `double` and
  `float`, also in the two-number form, a checked build and AVX2 at three and five limbs; what must
  not compile (`api.upward_k.reject.*`); the self-check; the example; the consumer, through
  `add_subdirectory` and `find_package`.

### Measured

*Measured* on 2026-12-11, `Interval<T, K>` at two to eight limbs in `float` and `double`, on an
Apple M3 Max (Apple clang 21) and an AMD EPYC 7452 (GCC 13, Clang 18), `-O2`, three runs each
([the results page](../results/bench-upward.md#any-number-of-limbs), files in
`results/upward-k/bench/`):

- three limbs over the generic kernels take 0.23 to 0.75 of the time of the shipped four limbs
  (the products 0.23 to 0.61, the sums 0.57 to 0.75): a program for which three limbs are enough
  gains from them;
- from five limbs on the time grows fast: at five limbs 1.3 to 2.1 times four limbs' for a sum and
  1.6 to 3.1 for a product, at eight limbs 2.4 to 4.0 and 6.5 to 17; a sum about linear in `K`, a
  product about as $K^3$ or faster;
- with GCC the kernels flattened from five limbs on (for its compile time, [The type](#the-type))
  cost 1.15 to 1.59 times Clang 18's inlined ones for the sums and 1.06 to 1.38 for the products on
  the same machine: the price of the compile time, measured, not offset;
- `float` the time of `double`, but for the products at five limbs on the AMD EPYC (1.14 to 1.26
  times, not studied);
- the functions on arrays, loops of the scalar kernels, take about the time of a loop of the
  operators, while those of four limbs, packed, take 0.17 to 0.41 of it on the AMD EPYC (0.49 to 1.0
  on the M3). The SIMD form argued above would gain about that much; it is left for a later step,
  the functions on arrays of this one being the per-element form.

Not measured: the generic kernels at two and four limbs against the shipped ones (the type never
uses them there; the generator's suite compares their values, not their times), more than eight
limbs, `-O3`, a checked build.

## References

- The probe: `experiments/upward-k/README.md` (sections 0 to 12, 13 for this page's
  measurements, and 14 to 17 for the steps W1, P1, W2 and W3), `experiments/upward-k/rocq/README.md`.
- [Two and four limbs rounded upward](upward-multi.md): the two-limb design, its decisions, rules,
  statements and the four-limb outline this page replaces.
- [BGM17](phase0/references.md#bgm17), [JMP17](phase0/references.md#jmp17),
  [JMMP16](phase0/references.md#jmmp16), [BJMP17](phase0/references.md#bjmp17),
  [QD](phase0/references.md#qd) (BSD-3-Clause, no code taken), [Knuth, TAOCP](phase0/references.md#knuth-taocp),
  [Møller 1965](phase0/references.md#moller65), [Dekker 1971](phase0/references.md#dekker71),
  [Higham](phase0/references.md#higham) (the error of recursive summation, chapter 4), Flocq
  ([references](phase0/references.md#proof-assistants), LGPL v3 or later, a build-time dependency of the
  proofs).
- D. M. Priest, *Algorithms for arbitrary precision floating point arithmetic*, ARITH-10, 1991:
  renormalization of expansions by repeated sums (the probe's literature table, verified there).
- J.-M. Muller, V. Popescu, P. T. P. Tang, *A new multiplication algorithm for extended precision
  using floating-point expansions*, ARITH-23, 2016 ([hal-01298195](https://hal.science/hal-01298195)):
  a generic product summed by levels, under rounding to nearest (the probe's literature table).
