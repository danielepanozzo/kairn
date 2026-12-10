# A generic number of limbs for the round-up interval and ball (feasibility probe)

**EXPERIMENT. Nothing here is part of the library, and no bound stated here is proved unless it is
marked *machine-checked*.** This probe asks one question: should the round-up interval arithmetic of
k limbs (and a round-up ball of k limbs) be written and proved once for every k, rather than once per
k as the two-limb type was (`include/kairn/upward2.hpp`, version 0.6.0) and as the four-limb design
plans (`docs/developer/design/upward-multi.md`)? Every claim below carries one label:

- *machine-checked*: a Rocq 9.0.1 + Flocq 4.2.2 theorem in `rocq/`, closed, its axioms printed by
  `rocq/UpkAudit.v`;
- *measured*: computed by the programs here, exactly (rational arithmetic or integer counts), on
  the cases said;
- *argued*: an argument in prose, not checked by a machine;
- *from the literature*: with the reference, its rounding mode and what was verified in it
  ([Literature](#11-literature)).

The model throughout is the library's real model: a format of precision $p$ with gradual underflow
below $\eta = 2^{e_{\min}}$ and no overflow, every operation rounded upward ($\mathrm{RU}$), $u =
2^{-p}$. An *upper expansion* of $k$ limbs is $z_0, \ldots, z_{k-1}$ with $z_i = \mathrm{RU}(z_i +
z_{i+1})$ for each adjacent pair (the two-limb "upper pair" invariant, pair by pair); its value is the
exact sum. An interval is two of them, $U$ (its upper bound) and $N$ (the negation of its lower
bound), as in the library's types.

## 0. The answer in short

**Recommendation (both types together): option B.** Write the networks, and prove their real-model
theorems, once for every k; instantiate them at the k the library ships (4 next, then 3 and 8 if
asked); keep the IEEE layer (special values, overflow, the bridge to the generated code) per k, as
for two limbs. Details, costs and the risks in [Options and costs](#10-options-and-costs). In plain
words:

1. **A generic algorithm exists and is not slower.** One sum and one product, written as recursive
   definitions over lists, give *exactly* the shipped two-limb networks at k = 2 (the sum `add_r`:
   same operations, the library's results bit for bit; the product's lane network `pair_mul`: same
   operations and values) and, at k = 4, networks of the size of the experimental ones (127
   operations per lane for the sum against 118, 110 for the product against 108) and of the same
   speed (12.7 ns against 12.4 ns for the four-limb interval sum on the machine measured). The
   generic sum is about as accurate as the experimental one (worst cases $3.24u^4|v|$ against
   $3.22u^4|v|$ exhaustively at $p = 3$; $2.8$ against $11.2$ in binary64); the generic product is
   up to 1.8 times less accurate than the experimental `qmul` (*measured*, [Algorithms](#2-algorithms),
   [Constants](#4-constants), [Speed](#8-speed)). *Added after the probe*: the cause is the order of
   its sums, and a repaired generic product is as accurate as `qmul` or more at k = 4, with one
   operation more than the probe's (111 per lane against 110; `qmul` has 108)
   ([section 13](#13-after-the-probe-the-products-accuracy-and-the-fallbacks-passes)).
2. **The containment proof is generic and cheap; the width bound is the hard part, for every
   option.** Containment needs no accuracy argument at all under rounding upward: every operation
   rounds up, so every network is an upper bound for all real inputs. The generic sum's upper bound,
   output format and its instances were machine-checked (see [the Rocq sample](#5-the-rocq-sample)).
   The width bound (how far above the exact value the result can be) is where the two-limb proofs
   spent their effort, and no generic proof of it exists in the literature for any rounding mode
   that applies here (*from the literature*). *Added in step W1*: a width bound relative to the
   exact value alone, $A_k u^k|v| + B_k\eta$, is **false** for the accurate sum from k = 3 on, in
   every precision, binary64 included: once the operands cancel by a whole level, the rounding of
   the last level, of the order of $u^{k+1}(|x| + |y|)$, is no longer bounded by a multiple of
   $u^k|v|$; with operands built for it the excess is $(2^p - 1)|v|$ at k = 3 and $(2^{2p} - 1)|v|$
   at k = 4. What holds is a mixed bound, $D_k(u^k|v| + u^{k+1}(|x| + |y|)) + 16\eta$ with $D$ at
   most 3.9 at k = 3 and 6.6 at k = 4 measured
   ([section 14](#14-step-w1-the-width-claim-relative-to-the-result-and-the-passes)). The runs below
   missed it: their "far from underflow" filter removed nearly all such cases. *Added in step W2*:
   the mixed bound is machine-checked for every k >= 3, without the $\eta$ term, under $p \ge 4$
   and $2k + 1 \le 2^p$, with a proved $D_k$ far above the measured one (4480 at k = 3)
   ([section 16](#16-step-w2-the-sums-mixed-bound-proved-for-every-k--3)). *Added in step W3*: the
   product's bound relative to the exact value, with no $\eta$ term, is machine-checked at k = 3
   and 4 above an explicit threshold ($768u^3|v|$ and $10752u^4|v|$ for $p \ge 7$, $|v|$ at least
   64, resp. 1024, in the first lane), and the product's result needs no pass there; it is false
   below $|v| \approx 1$ in binary64, and false for the generic product from k = 6. Added after
   the step: the same bounds at every size of the result under a condition on the operands' limbs
   (the heads' product $\ge \eta/\rho^{k+1}$, and a second limb 0 or the products of a head by a
   second limb $\ge 16\eta$, resp. $64\eta$; in the mirror lanes the heads' condition alone)
   ([section 17](#17-step-w3-the-products-width-bound-proved-at-three-and-four-limbs-under-a-condition-on-the-limbs)).
3. **The invariant needs a test from k = 3 on, and the fallback must renormalize up to k − 2 times.**
   The last pair of limbs is canonical by construction for every k; the others are not (rarely on
   random operands, but most results of deep cancellations). The four-limb design's fallback
   (renormalize once, else round to two limbs) stays sound but loses all but two limbs after deep
   cancellations from k = 5 on; renormalizing up to k − 2 times was always enough (*measured*,
   [The invariant](#3-the-invariant); exhaustively too, [section 13](#13-after-the-probe-the-products-accuracy-and-the-fallbacks-passes)).
4. **A round-up ball is not cheaper than the round-up interval, and needs more proof.** On a
   machine with two-double vectors the interval's two lanes cost one: the k-limb ball's centre costs
   what the whole interval costs (*measured*). Its containment, unlike the interval's, *depends on*
   the width bound of the centre's network (*argued*), and its subtraction and its products of
   negative centres need a k-limb negation that rounding upward does not give for free: negating an
   upper expansion makes its tails positive, and the networks then keep only two limbs' accuracy
   (*measured*: errors of about $2u^2(|x| + |y|)$ at k = 3, 4, 5, 6, 8). So the ball shares the interval's networks and
   their theorems, and adds a negation network, the radius formulas and the width bound as a
   *soundness* theorem ([The round-up ball](#9-the-round-up-ball)).
5. **Linking the generic theorems to each k's listing by computation stops at k = 4.** Proving that
   an unrolled listing equals the generic definition by conversion took 0.7 s at k = 3, about 100 s
   at k = 4, and did not finish in 15 minutes at k = 6 (*measured*); the library's bridge recipe
   works on the same terms. A generic k beyond 4 needs the link done once at the level of programs
   (*argued*, [The per-k link](#6-the-per-k-link)).

What would change the recommendation: a generic width-bound proof that turns out much harder than a
per-k one (then option A at k = 4 only, the generic definitions kept for testing); or a client that
needs only k = 4, never 3 or 8 (then A is cheaper by the generic induction's overhead). See
[Options and costs](#10-options-and-costs).

## 1. What was done, and the files

| File | What it is |
|---|---|
| `py/upk.py` | The reference model, exact rational arithmetic: the format, the counted operations, the building blocks, the generic sum `add_k` and product `mul_k`, the invariant's test and fallback, ports of the shipped two-limb kernels and of the experimental four-limb networks, the interval product's case table, the ball prototypes. |
| `py/sanity.py` | The k = 2 identities (generic = shipped, values and operation counts) and quick checks for k = 3 to 5. |
| `py/sample.py` | Sampled measurements in binary64 (or any format), six classes of operands; `results/sample_*.txt`. |
| `py/crosscheck.py` | Random cases through the C++ toy port and the Python model, compared value for value. |
| `py/gen_cpp.py` | Traces the model's networks into straight-line C++ for any k: `cpp/gen_unrolled.hpp` (generated, not committed: about 200 KB; a comment before each network gives its operation count). |
| `cpp/toy.hpp`, `cpp/exhaustive.cpp`, `cpp/run_exhaustive.sh` | The same networks on integers (exact), and the exhaustive runs over every pair of canonical expansions in small formats; `results/exhaustive/*.txt`. |
| `cpp/timing.cpp` | The timing probe (Apple M3 Max). It times the experimental four-limb header for comparison, which has since been removed: it builds from a checkout of version 0.6.0 or earlier. |
| `cpp/hybrid.hpp`, `cpp/mulv.hpp`, `py/mulfix.py`, `py/sample_mul.py` | Added after the probe ([section 13](#13-after-the-probe-the-products-accuracy-and-the-fallbacks-passes)): the hybrids of `qmul` and `mul_k`, the variants of `mul_k` and its repair, their binary64 samples; `cpp/exhaustive.cpp`'s modes `hyb`, `gen`, `same` and `passes`. |
| `rocq/` | The machine-checked sample: definitions over lists for every k, the generic theorems, the instances, the per-k link ([below](#5-the-rocq-sample)). |
| `py/w1/`, `rocq/UpkPasses.v` | Added in step W1 ([section 14](#14-step-w1-the-width-claim-relative-to-the-result-and-the-passes)): the counterexamples to the width claim relative to the result, the candidate claims measured, the passes proved. `py/w1/sim.py` is an integer model of the blocks (counts of $\eta$) for fast searches; `t10.py` and `t12.py` the structural checks behind the proof of the passes; `wk.py`, `b64_sample.py`, `mechanism.py`, `counterexamples.py` the measurements of 14.4 on the exact model. |
| `cpp/wide.cpp`, `cpp/run_wide.sh`, `cpp/b64check.cpp`, `py/w1/gen_b64.py`, `py/w1/wide_crosscheck.py` | Added in step W1: the exhaustive runs in wide formats (`toy.hpp`'s networks, with `UPK_TRACK` recording every rounding's argument), their cross-check against the Python model, and the binary64 cases on the hardware; `results/w1/`. |
| `py/p1/check_levels.py` | Added in step P1 ([section 15](#15-step-p1-p_hyp-proved-under-two-hypotheses-on-the-precision)): the intermediate claims of the proof of `P_hyp`, measured where its hypotheses hold and where they fail; `results/p1/`. |
| `py/w2/check_excess.py` | Added in step W2 ([section 16](#16-step-w2-the-sums-mixed-bound-proved-for-every-k--3)): the intermediate claims of the proof of the sum's mixed bound, checked on the exact model before the proof; `results/w2/`. |
| `py/w3/` | Added in step W3 ([section 17](#17-step-w3-the-products-width-bound-proved-at-three-and-four-limbs-under-a-condition-on-the-limbs)): `net.py` the product's network of three and four limbs with every intermediate named, `claims.py` the intermediate claims of the proof of the product's width bound, `threshold.py` where the bound stops holding, `generic_k.py` the counterexample from k = 6, `limbs.py` the condition on the limbs checked on every lane; `results/w3/`. |

Nothing outside `experiments/upward-k/` was changed by the probe. The two models agree: 3000 random cases (precisions
3 to 6, k = 1 to 5, sums and products) through the C++ port and the Python model, 0 differences
(*measured*, `crosscheck.py`).

## 2. Algorithms

Every operation rounds upward. The building blocks are the two-limb ones (`Upward2RealSum.v`):
`two_sum` ($s = \mathrm{RU}(a+b)$ and the smaller of the two Knuth error terms), `fast_two_sum`,
`two_sum_nonpos` (both operands $\le 0$: then its error is exact), and one more for the product,
`two_sum3` ($s = \mathrm{RU}(a + b)$, $r = a - s$, then `fast_two_sum(r, b)`: the error of a sum whose
smaller operand is positive, which rounding upward cannot represent in one number, as two numbers;
the idiom of the experimental four-limb product, `renorm4_mul`).

**The sum** `add_k(x, y, m)` (`upk.add_k`), for upper expansions of k limbs:

1. *The heads.* $s_0, c_1 = $ `two_sum`$(x_0, y_0)$ and, for $j = 2..m$, the cascade of the
   four-limb design: $c_j$ the error of the previous step computed against the operand of larger
   magnitude (exact whenever the heads are far apart, the case where `two_sum`'s error is not a
   number under rounding upward, BGM17 Lemma 2.6).
2. *The other limbs.* $s_i, e_i = $ `two_sum_nonpos`$(x_i, y_i)$ for $i \ge 1$: exact, as both are
   $\le 0$.
3. *The levels.* Level $j$ holds $c_j$, $s_j$, $e_{j-1}$ and the errors carried from level $j-1$.
   Levels $1..m$ are gathered by `two_sum_nonpos` (exact: every term is $\le 0$), their errors
   carried one level down; the others are summed rounded up into one number.
4. *The head step.* $v, g = $ `two_sum`$(s_0, t_1)$.
5. *Renormalization.* Repeated vector sums from the bottom; each pass makes one limb, its errors
   (all $\le 0$) the next pass's terms; the pass that makes the last two limbs keeps no error:
   `two_sum`$(b_0, \mathrm{RU}\text{-sum of the rest})$, so the last pair is upper-normalized by
   construction.

At $m = k - 2$ and $k = 2$ this *is* the two-limb kernel `add_r`, operation for operation and value
for value (*measured*: `sanity.py`; and the C++ traced from it equals the library's
`kairn::upward::Interval<double, 2>` sum bit for bit on 1024 operands, `timing.cpp`; the instance is
also *machine-checked*, [below](#5-the-rocq-sample)). $m = k - 1$ gathers every level that can cancel
exactly ("accurate"); $m = k - 2$ is the two-limb listing's choice, accurate relative to the operands
only (table in [Constants](#4-constants)).

**The product** `mul_k(P, Q)` (`upk.mul_k`), for one lane of the interval product (both operands of
nonnegative value with tails $\le 0$, or the mirror the case table uses for the other bound):

1. $p = \mathrm{RU}(p_0 q_0)$; levels $0..k-2$ by products and their exact errors ($\mathrm{RU}$
   product and `fms`); levels $k-1$ and below by one chain of fused operations, from the lowest
   level up.
2. Levels $1..k-2$ gathered: first the terms of one sign in both lanes (products by a head, errors)
   by `two_sum_nonpos`, exact; then the products of two tails (positive in the first lane) by
   `two_sum3` at levels up to $k-3$ (exact) and `two_sum` at level $k-2$ (its loss is below
   $u^k$). Level $k-1$ is summed rounded up.
3. Renormalization as for the sum, with `fast_two_sum` at the top and `two_sum3` for the steps at
   positions up to $k-3$.

At k = 2 this *is* the two-limb `pair_mul` (*measured*, `sanity.py`). Two faults of a first version
were found by the measurements and fixed (both now in the model): a positive level-2 term far below a
negative level-1 sum made the product only three-limb accurate at k = 4 (`two_sum3` fixes it: it is
why the experimental `renorm4_mul` has that step), and gathering *every* term of a level by
`two_sum3` made the number of carried terms grow exponentially in k (gathering the one-signed terms
first makes it polynomial).

**Operation counts per lane** (*measured*, by tracing: `cpp/gen_unrolled.hpp`; the interval runs two
lanes at once in one vector of two doubles). Not counted: the invariant's test ($k - 2$ sums and
comparisons per lane) and the fallback (cold).

| k | sum, $m = k-1$ | sum, $m = k-2$ | product | the library's or experimental network |
|---|---|---|---|---|
| 1 | 1 | – | 1 | the one-limb type |
| 2 | 30 | **25 = `add_r`** | **9 = `pair_mul`** | the shipped two-limb kernels: 25 and 9 |
| 3 | 73 | 58 | 40 | – |
| 4 | 127 | 102 | 110 | experimental `qadd_accurate` 118, `qmul` 108 |
| 5 | 196 | 161 | 239 | – |
| 6 | 280 | 235 | 442 | – |
| 8 | 493 | 428 | 1130 | – |

The sum grows about as $7k^2$, the product about as $2k^3$ (the $k^2$ partial products, each gathered
across levels). The generic sum at k = 4 has 9 more operations than the hand-written `qadd_accurate`
(the cascade of the heads and one more level gathered); the generic product has 2 more than `qmul`.

## 3. The invariant

The invariant is the two-limb one applied to each adjacent pair: $z_i = \mathrm{RU}(z_i + z_{i+1})$.
*Argued*: it is equivalent to the strong form $z_i = \mathrm{RU}(z_i + z_{i+1} + \cdots + z_{k-1})$
for every $i$ (by induction from the bottom: the tail below $z_i$ lies in $(\mathrm{pred}(z_{i+1}) -
z_{i+1}, 0]$ shifted by $z_{i+1}$, which stays above $-\mathrm{gap}(z_i)$ because that gap is a number
of the format; the converse by the sandwich $z_i + z_{i+1} \ge z_i + \text{tail}$). With it, the
order of values is the lexicographic order of the limbs (*argued*, by induction), which the interval
product's case table and the maximum need. The generic invariant lemmas are in
`rocq/UpkInvariant.v` ([below](#5-the-rocq-sample)).

**What the networks guarantee by construction**: every limb after the first is $\le 0$ (each is the
error of a sum rounded up, or a sum of such) and the *last* pair is upper-normalized (the last
renormalization pass ends with `two_sum` or `fast_two_sum`, whose output is an upper pair for any
inputs) (*machine-checked* for the generic sum: format, later limbs $\le 0$, last pair; see
[below](#5-the-rocq-sample)). For k = 2 that is the whole invariant, which is why the two-limb type
needs no test. From k = 3 the pairs share limbs and nothing forces the upper pairs to hold:

| | binary64, five classes but deep cancellation | binary64, deep cancellations | exhaustive, k = 3, p = 4, $m = 2$ | exhaustive, k = 4, p = 3, $m = 3$ |
|---|---|---|---|---|
| results not canonical | 0 of 10 000 at k = 3 and at k = 4 | 1728 of 2000 (k = 3), 1972 of 2000 (k = 4) | 5 952 232 of $1.98\cdot10^{10}$ pairs | 24 000 916 of $5.9\cdot10^{9}$ pairs (`qadd_accurate`: the same number) |

So the generic type needs the test ($k - 2$ comparisons per lane, the last pair being free) and a
fallback. **The fallback** (*measured*): renormalize the result again, up to $k - 2$ times, keeping the
first canonical result; only then round to two limbs (which is canonical by construction). In every
sample (binary64, k = 4, 5, 6, 8, 300 deep cancellations each) $k - 2$ passes were enough and the
result was then exact or within the usual bound; the four-limb design's F-A (one pass, then two
limbs) reached its two-limb path in 892 of 2000 deep cancellations at k = 4 (harmless there: those
results had at most two significant limbs) but at k = 5, 6, 8 its two-limb path gave results
$10^{82}$ to $10^{178}$ times $u^k|v|$ above the exact value: sound, but useless
(`results/sample_k568_fallback_FA.txt`, and `py/fallback_passes.py`, whose output
`results/fallback_passes.txt` gives the passes needed over 300 deep cancellations per k: at most 1
at k = 3, 2 at k = 4, 3 at k = 5, 4 at k = 6, 6 at k = 8, that is $k - 2$, each time exact
afterwards). *Not proved*: that $k - 2$ passes always suffice (an argument would show that each pass
fixes at least the topmost failing pair). *Added in step W1*: *machine-checked* for every k under a
hypothesis on the network's result, which is measured, not proved
([section 14.3](#143-the-passes-proved)). *Added in step P1*: that hypothesis *machine-checked*
for every k >= 3 under two hypotheses on the precision, $p \ge 4$ and $2k + 1 \le 2^p$
([section 15](#15-step-p1-p_hyp-proved-under-two-hypotheses-on-the-precision)). *Added after the probe*: the exhaustive runs of
[section 13](#13-after-the-probe-the-products-accuracy-and-the-fallbacks-passes) confirm the $k - 2$
passes and refute that argument.

## 4. Constants

The width claims of the two-limb type are proved as $A|v| + B$, $v$ the exact bound: $A = 64u^2$, $B
= 16\eta$ for the sum, $A = 40u^2$, $B = 8\eta$ for the product (`Upward2RealSum.v`
`add_r_excess`, the product's `pair_mul_excess`). Below, $E$ is the excess of the computed bound over
the exact one; "rel" is $E/(u^k|v|)$ for $|v| \ge 2^{e_{\min} + p(k+1)}$ (far from underflow),
"ops" is $E/(u^k(|x| + |y|))$, "all" is $E/(u^k|v| + \eta)$ over every case.

**Exhaustive** (*measured*, `cpp/exhaustive.cpp`, every pair of canonical expansions whose heads are 0
or of magnitude in the range said, both signs; the counts are of pairs; the files in
`results/exhaustive/`; run on 56 threads of a Linux machine with two AMD EPYC 7452, about an hour
in all):

| k | format, heads | algorithm | pairs | rel | ops | all | above the two-limb proved bound |
|---|---|---|---|---|---|---|---|
| 2 | $p = 5$, $e_{\min} = -20$, $[2^{-2}, 2^2)$ | sum, $m = 0$ (`add_r`) | $6.5\cdot10^{8}$ | 4.80 | 4.08 | 4.80 | 0 of $64u^2\|v\| + 16\eta$ |
| 2 | $p = 6$, $e_{\min} = -24$, $[2^{-2}, 2^2)$ | sum, $m = 0$ (`add_r`) | $1.4\cdot10^{10}$ | 4.90 | 4.04 | 4.90 | 0 |
| 2 | $p = 5$ | sum, $m = 1$ | $6.5\cdot10^{8}$ | 2.00 | 2.00 | 2.00 | 0 |
| 2 | $p = 5$ | product (both lanes, two cases per pair) | $6.5\cdot10^{8}$ | 12.1 | – | 12.1 | 0 of $40u^2\|v\| + 8\eta$ |
| 3 | $p = 3$, $e_{\min} = -14$, $[2^{-1}, 2^2)$ | sum, $m = 2$ | $1.9\cdot10^{8}$ | 5.03 | 1.99 | 21.5 | – |
| 3 | $p = 3$ | sum, $m = 1$ | $1.9\cdot10^{8}$ | 34.8 | 6.49 | 140 | – |
| 3 | $p = 4$, $e_{\min} = -18$, $[2^{-1}, 2^2)$ | sum, $m = 2$ | $2.0\cdot10^{10}$ | 3.86 | 2.00 | 28.0 | – |
| 3 | $p = 4$ | sum, $m = 1$ | $2.0\cdot10^{10}$ | 49.2 | 7.36 | 404 | – |
| 3 | $p = 3$ | product (both lanes) | $1.9\cdot10^{8}$ | 19.0 | – | 18.9 | – |
| 3 | $p = 4$ | product (both lanes) | $2.0\cdot10^{10}$ | 28.5 | – | 30.2 | – |
| 4 | $p = 3$, $e_{\min} = -16$, $[2^{-1}, 2^1)$ | sum, $m = 3$ | $5.9\cdot10^{9}$ | 3.24 | 1.97 | 16.5 | – |
| 4 | $p = 3$ | sum, $m = 2$ | $5.9\cdot10^{9}$ | 22.1 | 8.52 | 113 | – |
| 4 | $p = 3$ | experimental `qadd_accurate` | $5.9\cdot10^{9}$ | 3.22 | 1.97 | 16.5 | – |
| 4 | $p = 3$ | product (both lanes) | $5.9\cdot10^{9}$ | 67.0 | – | 103 | – |
| 4 | $p = 3$ | experimental `qmul` (both lanes) | $5.9\cdot10^{9}$ | 37.7 | – | 103 | – |

No result in any run failed to be an upper bound, had a positive later limb, or had a last pair that
was not upper-normalized; every result that was not canonical was made canonical by the fallback.
(At these tiny precisions $u$ is large, so the "all" column, which includes results near
underflow, is inflated: in binary64 it stays below 3 for the sums.)

**Sampled, binary64** (*measured*, `py/sample.py`, exact rational arithmetic; 2000 pairs per class and
k for k = 2, 3, 4, 300 for k = 5, 6, 8; classes: random magnitudes, far magnitudes, partial, one-level
and deep cancellations, near underflow; `results/sample_k234.txt`, `results/sample_k568.txt`). The
largest "all" over the six classes, after the fallback:

| k | sum, $m = k-1$ | sum, $m = k-2$ | product, both lanes | experimental four-limb |
|---|---|---|---|---|
| 2 | 2.0 | 5.7 (`add_r`) | 12.4 (`pair_mul`) | – |
| 3 | 2.0 | $4\cdot10^{50}$ (ops: 8.8) | 32 | – |
| 4 | 2.8 | $2\cdot10^{66}$ (ops: 17) | 94 (first lane: 56) | `qadd_accurate` 11.2, `qmul` (first lane only) 32 |
| 5 | 1.8 | – | 241 | – |
| 6 | 1.4 | – | 866 | – |
| 8 | 1.1 | – | $1.6\cdot10^{4}$ | – |

**Reading.** The accurate sum ($m = k-1$) stays within about $2u^k|v| + 2\eta$ for every k measured,
relative to the *result* even under deep cancellation. *Corrected in step W1*: **not** under a
cancellation of a whole level or more, which these runs hardly saw far from underflow: in the
exhaustive formats such results are below the filter $|v| \ge 2^{e_{\min} + p(k+1)}$ (their excess
went into the "all" column's $\eta$), and the binary64 classes draw random tails, for which the
loss is rarely large. The excess there is of the order of $u^{k+1}(|x| + |y|)$ and is not bounded
by any multiple of $u^k|v|$ ([section 14](#14-step-w1-the-width-claim-relative-to-the-result-and-the-passes)). The two-limb listing's choice $m = k - 2$ is
accurate relative to the *operands* only from k = 3 on (one level of cancellation leaves a level
rounded): a k-limb interval whose width claim is relative to $|v|$ needs $m = k - 1$ (as the
four-limb design's `qadd_accurate`). The product's constant grows with k, roughly threefold per
limb (12, 32, 94, 241, 866, $1.6\cdot10^4$): many rounded terms at levels $k-1$ and below. The proved
two-limb constants are 13 times (sum) and 3.3 times (product) the measured worst cases.

**A generic bound** (*argued*, rough): in the style of the two-limb proof, each rounding whose error
the network drops is at most $2u$ times its result, and the results at the lowest kept level are at
most about $(2u)^{k-1}|v|$ after the head step; the number of such roundings grows linearly in k for
the sum. So a proof would give $E \le A_k u^k |v| + B_k \eta$ with $A_k$ of the order of $c \cdot k
\cdot 2^k$ ($c \approx 8$ reproduces the proved 64 at k = 2), that is hundreds at k = 4 and tens of
thousands at k = 8, against a measured 2 to 3. Like the two-limb constants, those would be honest but
loose; sharper ones cost more proof. *Corrected in step W1*: this argument is wrong from k = 3 on;
the last level's terms are not bounded by $|v|$ under deep cancellation, and the bound does not
hold ([section 14](#14-step-w1-the-width-claim-relative-to-the-result-and-the-passes)).

| k | sum: generic $A_k$ (the guess $8k2^k$; at k = 2 the proved 64) | measured worst ($u^k\|v\|$, binary64 / exhaustive) | ratio |
|---|---|---|---|
| 2 | 64 (*machine-checked*, `add_r_excess`, for $m = 0$) | 2.0 / 2.0 ($m = 0$: 5.7 / 4.9) | 11 (against $m = 0$) |
| 3 | about 190 (*argued*) | 2.0 / 5.0 ($p = 3$) | about 40 |
| 4 | about 510 (*argued*) | 2.8 / 3.2 ($p = 3$) | about 160 |
| 8 | about 16 000 (*argued*) | 1.1 / – | about 15 000 |

For the product the proved two-limb constant is $40u^2$ against a measured $12.4u^2$ (ratio 3.3); no
generic form is guessed here, the measured constant growing about threefold per limb.

## 5. The Rocq sample

`rocq/` (its own README has the details, the statements in plain words and the effort record).
Everything there is in the real model (no overflow, no IEEE layer), 1935 lines of Rocq (353 of them
generated), and *machine-checked*: built with Rocq 9.0.1 + Flocq 4.2.2 in the project's Rocq
container on a Linux machine (two AMD EPYC 7452), `sh build.sh` exit 0, and `sh build.sh audit` printing for each
of the 23 main theorems exactly the four axioms of `proofs/audit/allowed_axioms.txt` (the classical
reals' `sig_not_dec`, `sig_forall_dec`, `classic`, and `functional_extensionality_dep`); no
`Admitted`, `admit`, `Axiom` or `Parameter` in any file.

The definitions (`UpkDefs.v`) transcribe `py/upk.py`'s sum operation for operation over lists of
reals, from the two-limb file's own blocks. **Proved for every k, every m and all real operands of
the same length** (one theorem each, by induction, nothing per k):

| theorem | what it says |
|---|---|
| `add_k_upper` | the generic sum is an upper bound of the exact sum |
| `add_k_length`, `add_k_format` | it has k limbs, each a number of the format |
| `add_k_tail_nonpos` | every limb after the head is $\le 0$ |
| `add_k_last` | its last pair is upper-normalized, by construction |
| `gadd_correct` (through `safe_n_correct`) | the guarded sum (the network, the test, the fallback with up to $k-2$ renormalization passes, or any number) is canonical, an upper bound, of k limbs |
| `canonical_strong` | the pairwise invariant is equivalent to the strong one, $z_i = \mathrm{RU}(z_i + \cdots + z_{k-1})$ |
| `head_round`, `head_nonpos_iff`, `truncate` | the head is $\mathrm{RU}$ of the value; its sign is the value's; a prefix of a canonical list is canonical and still an upper bound |
| `canonical_unique`, `lexlt_iff`, `lexmax_value` | one representation per value; the lexicographic order of limbs is the order of values; `lexmax` is the maximum |
| `ball_add_contains`, `ball_add_cheap_contains`, `ball_gadd` | the two-lane ball sum contains $X + Y$ for every k, for any sum that is an upper bound and keeps the length (the naive negation included: containment, not accuracy) |
| `ball_add_A2` | the one-lane a-priori ball sum, k = 2 only, from the proved `add_r_excess` ($p \ge 6$) |
| `add_k_2_is_add_r` | at k = 2, $m = 0$, the generic sum **is** `Upward2RealSum.add_r` (`reflexivity`, 0.005 s) |

None of the generic proofs uses a lemma of exactness: soundness of the round-up sum does not depend
on k. **Not proved**: that the network alone is canonical for k ≥ 3 (only its last pair; the test
and fallback make every result canonical); the generic product (not transcribed); any width bound
beyond the library's k = 2 one; the ball's a-priori form beyond k = 2. The step from an excess bound
to the radius is already generic (`a_priori_radius`), so a generic excess bound would carry
`ball_add_A2` to every k with no new work on the ball.

*Added in step W1*: `rocq/UpkPasses.v` (786 lines), the guard's passes and the exactness of the
gathered levels, for every k ([section 14.3](#143-the-passes-proved)); the audit now prints the same
four axioms for 32 main theorems.

**Effort** (*measured*): the generic files compile in 1.3 to 2.2 s each; the agent's run from
brief to audited build took about 45 minutes of wall time (140 tool calls). What was hard: one format
fact for the strong invariant ($\mathrm{pred}(a) - a$ is a number of the format), not in the
two-limb file; section-variable plumbing; and the per-k link below.

## 6. The per-k link

`rocq/gen_unrolled.py` runs `upk.add_k` with symbolic operands and writes, for each k, the
straight-line listing a k-limb kernel would execute (`UpkUnrolled.v`); a lemma says the listing *is*
the generic definition (by `reflexivity`, the kernel's conversion), and the generic theorems then
hold for the listing with no per-k proof (*machine-checked* for k = 2, 3, 4). The cost (*measured*,
the same container; times of `reflexivity` and of `Qed`, this probe's last run; the k = 6 run was
the Rocq agent's):

| k, m | operations | term size with every `let` inlined | `reflexivity` + `Qed` |
|---|---|---|---|
| 2, 0 | 25 | 778 | 0.002 s |
| 2, 1 | 30 | 1 858 | 0.006 s |
| 3, 2 | 73 | 422 609 | 0.7 s |
| 4, 3 | 127 | $1.4\cdot10^{8}$ | 96 s (49 + 47) |
| 6, 5 | 280 | $1.6\cdot10^{13}$ | stopped at 900 s and 585 MB, unfinished |
| 8, 7 | 493 | $2.3\cdot10^{18}$ | not attempted |

The time follows the inlined term size, not the number of operations (`two_sum` uses its sum three
times, so every level multiplies the size, and the kernel compares trees without the sharing). The
library's IEEE bridge recipe (`IeeeUpward2Glue.v`: the generated function equal to a run of an
instruction list, the real run computed by `cbv` and matched syntactically against the real-model
function) works on the same inlined terms, so it will meet the same growth: fine at k = 2, minutes at
k = 4, out of reach from k = 6 (*argued*; the IEEE-side step was not measured).

**What the bridge needs for a generic k** (*argued*, sketched in `rocq/README.md`): never compare
terms, only programs. Write the network once over an interface of operations, so that one
instance is `add_k` (on reals) and another emits the bridge's instruction list, `add_k_prog k m`;
prove once, for every k, that running `add_k_prog k m` on the real model gives `add_k` (a simulation
argument, one lemma per instruction and one induction per combinator, nothing computing on reals);
then each k's listing is checked by an equality of instruction lists, linear in its length (about
500 instructions at k = 8). Estimated 600 to 1000 lines; not attempted. The generator side has the
same shape: the IR listing of a k-limb kernel would be emitted from the one definition (as
`py/gen_cpp.py` and `rocq/gen_unrolled.py` already do from the model), not written by hand.

The C++ side has the same link without proof: `py/gen_cpp.py` traces the model's definitions into
straight-line code for any k (`cpp/gen_unrolled.hpp`), and at k = 2 the result equals the library's
kernel bit for bit (*measured*, the sum on 1024 operands; the product's lanes agreed on 913 of 1024,
the others differing by the operand order of the mirror lane, which `pair_mul` is not symmetric in).
In the library this tracing is what the generator already does with its IR; a generic kernel
description that expands to the IR for a given k would replace hand-written listings.

## 7. The product

- **Algorithm**: above; one lane of the interval product, its case table (which lanes, which
  operands, negated or not) being the two-limb one, which does not depend on k (*argued*: it uses
  only signs and the order of values, both read from the heads, the lexicographic order of upper
  expansions serving for the maxima).
- **Counts**: 9, 40, 110, 239, 442, 1130 operations per lane for k = 2, 3, 4, 5, 6, 8 (108 for the
  experimental four-limb network).
- **Measured**: within $12u^2$, $32u^3$, $94u^4$ (both lanes, binary64), growing about threefold
  per limb; the experimental `qmul` is within $32u^4$ (its first lane; the generic product's first
  lane: $56u^4$). Exhaustively at k = 4, $p = 3$, both lanes: $67u^4|v|$ for the generic product,
  $38u^4|v|$ for `qmul` (*measured*). So at k = 4 the generic product is up to 1.8 times less
  accurate than the hand-written one, with 2 more operations; where the difference comes from was
  not investigated by the probe. *Added after the probe*: the order of its sums at levels $k - 2$
  and $k - 1$; a repaired order is as accurate as `qmul` or more
  ([section 13](#13-after-the-probe-the-products-accuracy-and-the-fallbacks-passes)).
- **The slow path** "the one-limb product on the heads, padded with zeros" (the two-limb decision 9)
  is valid for every k (*argued*): the one-limb product of the heads' upper bounds is an upper bound of
  the product for the lanes where both operands are of nonnegative value (truncating an upper
  expansion to its head only raises it), and a padded number is a canonical expansion. In the other
  lane the same argument applies to the mirrored operands. It gives no width bound, as at two limbs.
- **Where the difficulty lies** (*argued*): (1) the positive products of two tails: under rounding
  upward a small positive term cannot be absorbed exactly in one number (BGM17 Lemma 2.6), so the
  product needs `two_sum3` and its two-number error, which costs terms and makes the gathering's
  shape depend on k; (2) the width bound: $k^2$ partial products, of which those of levels $k-1$
  and below are rounded, and the constant grows quickly (measured above); (3) the case table and the
  fast-path lemmas (in range the product takes its fast path) are the two-limb ones, but their
  proofs mention the limbs and would need to be redone generically.

## 8. Speed

*Measured*: `cpp/timing.cpp` on an Apple M3 Max (one core), Apple clang 21, `-O3 -DNDEBUG
-ffp-contract=off -frounding-math`, under `kairn::upward::Scope`; throughput of `z[i] = x[i] op y[i]`
over 1024 elements, best of 9 trials, and the latency of a chain `s = s + x[i]`; positive operands
for the products. The generic interval runs its two lanes in one vector of two doubles (the
library's layout); its product is the first case of the case table only (both intervals positive: no
case selection), so it is a lower bound of a full product's cost. The ball prototype is one lane plus
a radius ([The round-up ball](#9-the-round-up-ball)); its constants are placeholders.

| type | x + y (ns) | x · y (ns) | chain s + x (ns) |
|---|---|---|---|
| library `kairn::upward::Interval<double, 2>` | 2.53 | 1.42 | 8.68 |
| library `kairn::Ball<double, 2>` (rounding to nearest, no scope) | 1.98 | 1.61 | 7.48 |
| experimental four-limb interval | 12.44 | 12.28 | 24.62 |
| generic interval, k = 2, $m = 0$ (the network of the library's sum) | 1.71 | 1.08 | 8.10 |
| generic interval, k = 2, $m = 1$ | 2.09 | 1.10 | 8.68 |
| round-up ball prototype, k = 2 | 2.47 | 1.22 | – |
| generic interval, k = 3 | 6.42 | 4.47 | 16.44 |
| round-up ball prototype, k = 3 | 6.23 | 3.65 | – |
| generic interval, k = 4 | 12.65 | 12.58 | 24.01 |
| generic interval, k = 4, $m = 2$ | 9.92 | 12.44 | 19.74 |
| round-up ball prototype, k = 4 | 11.66 | 10.54 | – |
| generic interval, k = 6 | 28.97 | 58.54 | 40.08 |
| round-up ball prototype, k = 6 | 26.56 | 55.88 | – |
| generic interval, k = 8 | 55.61 | 164.66 | 59.89 |
| round-up ball prototype, k = 8 | 51.90 | 179.66 | – |

**Reading.** At k = 2 the generic code *is* the library's network (the library's 0.8 ns more for
the sum is its special values and its other checks, which the probe omits). At k = 4 the generic
interval is as fast as the experimental one (which includes its special values and its whole case
table: the comparison favours neither clearly). A generic implementation costs nothing in speed, as
long as each k is compiled to straight-line code (a loop over limbs at run time would not be: the
networks' shapes change with k). Beyond k = 4 the product's cubic growth dominates: 165 ns at k = 8.
These are one machine's numbers from a probe, not the library's benchmark protocol.

## 9. The round-up ball

**Representation chosen**: a centre that is a k-limb *upper expansion* computed by the interval's own
networks (one lane), and one radius, a number $\ge 0$ rounded upward; the ball is $\{x : |x - c| \le
r\}$, $c$ the exact value of the centre. Why: it reuses the interval's networks and their theorems
unchanged; every operation runs in the one rounding mode of `kairn::upward::Scope`, as the brief
asks ("a k-limb centre and a one-number radius rounded up"); the alternative, a centre rounded to
nearest as the library's `Ball<double, N>` has, needs a mode switch or a second set of kernels and is
the existing type's design.

**The library's `Ball<T, K>` today** (read in `include/kairn/ball.hpp`, `ball_operations.hpp`, the
proofs `Ball2.v`, `IeeeBallFinite.v`): K = 1 or 2 only; centre rounded to nearest; the radius computed
to nearest and then inflated by one fused step with constants rounded up (for the two-limb sum
$3u^2/(1-4u)$ relative, for the product the factor $(1+u)^6$, plus an absolute term at least the
smallest normal); no square kernel; its claims are containment and finiteness, with no bound on the
radius; its proofs are per K (`ball_add_2_correct`, `ball_mul_2_correct`). Nothing in the library is
proved for a generic number of limbs (the generic proofs that exist are over terms, lanes and
programs: `Summation.v`, `Folds.v`, `Program.v`, the bridges).

**The two ways to get a sound radius** for $c_z = $ `add_k`$(c_x, c_y)$ (*argued*):

- **Ball-A, an a priori bound**: $r_z = \mathrm{RU}(\mathrm{RU}(r_x + r_y) + \mathrm{RU}(A \cdot
  \mathrm{RU}(|c_{x,0}| + |c_{y,0}|) + B))$, with the centre network's *proved width bound*
  $A u^k(|x| + |y|) + B\eta$ folded into the constants (the heads bound the values: $|c| \le
  |c_0|(1 + 2u)$ for an upper expansion). Four operations more than the centre. Its soundness
  *needs the width bound*: for the interval that bound is a quality claim, for the ball it is the
  containment itself.
- **Ball-B, two lanes**: compute also $n = $ `add_k`$(-c_x, -c_y)$, an upper bound of $-(c_x + c_y)$,
  and add to the radius the spread $\mathrm{RU}$-sum of `add_k`$(c_z, n) \ge c_z - (c_x + c_y)$.
  Its soundness needs only the upper-bound chains (no accuracy argument), but it is two sums and a
  third for the spread, so at least twice the interval's cost; and it needs an *accurate* negation.

**The negation is the ball's own difficulty** (*measured* and *argued*). The negation of an upper
expansion has positive tails; under rounding upward a positive term far below a larger one cannot be
added exactly (BGM17 Lemma 2.6), so the networks run on negated operands keep only about two limbs'
accuracy. Measured in binary64: `add_k`$(x, -y)$ with the naive negation is within $4u^2|v|$ at
k = 2 (harmless: that is the two-limb accuracy) but from k = 3 on only within about $2u^2(|x| +
|y|)$: up to $6\cdot10^{17}u^3|v|$ at k = 3, $3.2\cdot10^{32}u^4|v|$ at k = 4, $10^{96}u^8|v|$ at
k = 8; the product of centres of mixed signs likewise (`results/sample_k234.txt`,
`results/sample_k568.txt`, rows "naive", "any signs"). The exhaustive runs show it only faintly,
as one limb's accuracy is a factor 8 to 32 at their precisions: at k = 4, $p = 3$ the two-lane
spread with the naive negation reaches $228u^4(|x| + |y|)$, that is $3.6u^2(|x| + |y|)$, against
$1.97u^4(|x| + |y|)$ for the centre itself (table below). The interval never meets this: it stores both lanes, each an upper
expansion of its own sign. A k-limb ball therefore needs, for subtraction and for products with a negative centre, a
negation network that turns $-c$ back into an upper expansion (*argued* sketch: $z_0 =
\mathrm{RU}(-c_0 - c_1)$, then the complement $z_0 + c_0$ exactly, which is a gap of the format, and
`two_sum` of that complement with the next limb, whose smaller operand is negative and therefore
exact; one step per limb, about $8k$ operations; not built here). Ball-B needs it for its second
lane as well.

**Generic algorithms of the ball** (*argued*; Ball-A form; $|c|$ meaning the head's magnitude
inflated by $1 + 2u$):

| operation | centre | radius (every operation rounded up) |
|---|---|---|
| sum | `add_k`$(c_x, c_y)$, invariant test and fallback | $r_x + r_y + A_k u^k (\|c_x\| + \|c_y\|) + B_k \eta$ |
| difference | `add_k`$(c_x, $ `neg_k`$(c_y))$ | the same |
| product | `mul_k` on the lane given by the centres' signs (with `neg_k`) | $\|c_x\| r_y + \|c_y\| r_x + r_x r_y + A'_k u^k \|c_x\|\|c_y\| + B'_k \eta$ |
| square | `mul_k`$(c, c)$ (or a square network: about 40% fewer products) | $2\|c\| r + r^2 + A'_k u^k \|c\|^2 + B'_k \eta$ |
| from an interval $[-N, U]$ | $U$ (or the midpoint, `add_k`$(U, $ `neg_k`$(N))$ halved) | the rounded-up head sum of `add_k`$(U, N)$, the width (both operands upper expansions: no negation; twice the half-width that the midpoint would allow) |
| to an interval | $U = $ `add_k`$(c, (r, 0, \ldots))$ | $N = $ `add_k`$($`neg_k`$(c), (r, 0, \ldots))$ |

**Invariant**: the centre's is the interval's (an upper expansion); the radius is a number $\ge 0$.

**The radius bound against measurements** (*argued* form, *measured* constants): Ball-A's radius
grows by the centre network's excess bound, so its generic bound is the sum's and the product's of
[Constants](#4-constants), $A_k$ and $A'_k$ there (the guess $8k2^k$ for the sum), and the radius a
ball needs is the centre's actual excess. Ball-B's radius grows by its spread, which bounds that
excess from above. Measured:

| k | format | centre's excess, sum: $E/(u^k\|v\|)$ / $E/(u^k(\|x\|+\|y\|))$ (Ball-A's need) | centre's excess, product (lanes) | Ball-B spread, naive negation: $w/(u^k\|v\|)$ / $w/(u^k(\|x\|+\|y\|))$ |
|---|---|---|---|---|
| 2 | exhaustive, $p = 5$, $m = 0$ | 4.80 / 4.08 | 12.1 | 114 / 4.11 |
| 3 | exhaustive, $p = 3$, $m = 2$ | 5.03 / 1.99 | 19.0 | 160 / 25.1 |
| 4 | exhaustive, $p = 3$, $m = 3$ | 3.24 / 1.97 | 67.0 | 384 / 228 |
| 2 | binary64 | 2.0 / at most 2.0 | 12.4 | $1.2\cdot10^{33}$ / 4.0 |
| 3 | binary64 | 2.0 / at most 2.0 | 32 | $3.4\cdot10^{66}$ / $2.9\cdot10^{16}$ |
| 4 | binary64 | 2.8 / at most 2.8 | 94 | $10^{98}$ / $3.0\cdot10^{32}$ |
| 8 | binary64 | 1.1 / at most 1.1 | $1.6\cdot10^{4}$ | $4\cdot10^{225}$ / $1.6\cdot10^{96}$ |

(Binary64: `results/sample_*.txt`, the largest over the six classes; the columns over $|v|$ exclude the
results near underflow. The exhaustive files: `results/exhaustive/k*_ball.txt`, `k*_mul.txt`.) So
Ball-A with a proved $A_k$ is the accurate choice: its radius grows by $A_k u^k(|c_x| + |c_y|)$, a
few hundred times the need at k = 4. Ball-B with the naive negation is sound
(*machine-checked*, below) but its radius grows by about $4u^2(|x| + |y|)$ for every k, so a k-limb centre
then buys nothing over two limbs; with an accurate negation `neg_k` its spread would be the sum's
excess bound measured twice (both lanes), within about $2 \cdot 2.8\,u^k|v|$ in the cases measured
(*argued*, not built).

**Speed** (*measured*, [Speed](#8-speed)): the Ball-A prototype at k = 2, 3, 4 costs 2.5, 6.2,
11.7 ns per sum, against 2.1, 6.4, 12.7 ns for the generic *interval*: on a machine with vectors of
two doubles the interval's second lane is free, so a round-up ball of k limbs is not faster than the
round-up interval of k limbs; it only stores $k + 1$ numbers instead of $2k$. (The library's
rounding-to-nearest `Ball<double, 2>` costs 1.98 ns per sum.)

**Machine-checked sample**: (*machine-checked*, `rocq/UpkBall.v`) the two-lane ball sum contains
$X + Y$ for every k and any sum that is an upper bound (`ball_add_contains`; the containment holds
even with the naive negation, whose accuracy is the problem above); its centre is canonical with the
guarded sum (`ball_gadd`); the one-lane a-priori sum (Ball-A) contains $X + Y$ at k = 2, from the
proved two-limb excess bound (`ball_add_A2`); its step from an excess bound to the radius is generic
(`a_priori_radius`). Not proved: Ball-A for k ≥ 3 (it waits for a generic excess bound), any
product, the negation network.

**What the ball shares with the interval, and what it needs of its own**:

| | interval | ball |
|---|---|---|
| the networks `add_k`, `mul_k`, their upper-bound and format theorems | yes | yes (the same) |
| the invariant's test and fallback | yes | yes (the same) |
| the width bound | a quality claim | **the containment itself** (Ball-A) |
| the case table, the order of values, the maxima | yes | the sign of the centre only |
| a negation network `neg_k` | no (the lanes swap) | yes, from k = 3 |
| radius formulas, their rounding | no | yes (short, one-limb arguments) |
| conversions | — | both ways, through `add_k` and `neg_k` |
| special values, overflow, the bridge | per k | per k |

## 10. Options and costs

The options of the brief, for the interval and the ball together. Costs in agent-days (one agent's
run from brief to landed branch, the unit of the design page's estimates; guesses calibrated on the
two-limb work, about 17 such steps from M1 to M9, and on the Rocq sample's effort
(1935 lines, about 45 minutes of an agent's run for the generic sum's soundness, the
invariant and the two-lane ball, [the Rocq sample](#5-the-rocq-sample))).

**A. Direct per-k proof at k = 4** (the design page's Q0 to Q4). Interval: Q0 3, Q1 to Q4 about 8
(listings, sums, products, library), plus the four-limb width bound if wanted (the design page leaves
it for later; by the two-limb experience 3 to 4 more). Ball at k = 4: the negation network and its
proof 2, the radius kernels and statements 2, the width bound now *required* (3 to 4, shared with
the interval's), the type and tests 2. **Total about 20 to 23 for both at k = 4, and the same again
for each further k** (minus what the IR and bridge reuse: perhaps 60% of it per k).

**B. Generic real-model theorems, per-k IEEE layer** (recommended). The generic sum's definitions,
upper bound, format, last pair, the invariant and the guarded sum with its $k - 2$-pass fallback:
done by this probe's sample for soundness (`rocq/`), 1 to 2 to bring into the library's tree and
style; the generic product's upper bound and format, 2; the generic width bounds of sum and product,
6 to 10 (the risk: the induction over levels and renormalization passes; the two-limb proofs needed
3 sessions for both bounds with fixed shapes); the generic negation and the ball's radius theorems,
3; the program-level link `add_k_prog` (one simulation proof for every k, [the per-k
link](#6-the-per-k-link)), 2 to 3, needed from k = 6 on (at k = 4 the conversion still works, in
about 100 s per listing). Then per k: the listings generated from the definitions, the IEEE layer
through the existing bridge (special values, overflow), the type and tests: 5 to 6 for k = 4, 3 to 4
for each further k (the theorems are instances). **Total about 20 to 27 for interval and ball at
k = 4, then 3 to 4 per k.** Break-even with A at the second k.

**C. Fully generic, the IEEE layer included.** On top of B, the bridge and the special values over
lists: the bridge works on concrete programs (`IeeeBridgeUp.v`: lists of instructions, run by
computation), so a generic IEEE theorem needs a generic program `add_k_prog k` and a proof that its
run is the real model's run for every k, plus generic special-value reasoning (where the NaNs and
infinities go through k-dependent selects). Perhaps 6 to 10 more than B, high risk (nothing like it
exists in the library or the literature), and it buys only that new k need no per-k work. **Not
recommended** unless the library wants k chosen at run time (the plan's Milestone 6 mentions it).

**Risks of B**, in order: the generic width bound (the induction may need a stronger invariant than
"each level within $(2u)^j$"; fallback: prove it per k for the shipped k only, keeping the generic
containment, which is then option A for the bound alone); the $k - 2$-pass fallback (not proved to
suffice; fallback: keep the two-limb path, which is sound, and claim the width only where the test
passes); the product's growth beyond k = 4 (a better gathering, as in MPT16 for rounding to nearest,
would be its own study).

**What evidence would change it**: the generic width bound taking more than about 12 agent-days to
prove (then A for the bound); a decision to ship only k = 4 (then A, using the generic definitions as
the testing oracle); the ball not wanted at k ≥ 3 (then its negation and radius work drop out of
both options alike).

## 11. Literature

Searched for: generic-k floating-point expansions under directed rounding, interval or ball
arithmetic on expansions, formal proofs of expansion arithmetic. *From the literature*, with what was
verified in each source (by reading the cited paper; "not verified" otherwise). No source gives a
generic-k accuracy result under rounding upward, nor a generic-k proof under any rounding of a sum or
product (only renormalization).

| Source | Rounding | Generic in k | Machine-checked | What it gives here |
|---|---|---|---|---|
| Priest, *Algorithms for arbitrary precision floating point arithmetic*, ARITH-10, 1991 | any faithful | yes | no | exactness and nonoverlap of test-guarded sums and products; no accuracy bound (verified: Lemma 1, Propositions 2–5) |
| Shewchuk, *Adaptive precision floating-point arithmetic and fast robust geometric predicates*, DCG 18, 1997 | to nearest (some results need ties to even) | yes | no | expansion sums; not under rounding upward (verified: Theorems 6–23) |
| Joldes, Marty, Muller, Popescu, *Arithmetic algorithms for extended precision using floating-point expansions*, IEEE TC 65(4), 2016 (hal-01111551) | to nearest | yes (sum and product not analysed) | no | the renormalization's shape (verified) |
| Popescu, PhD thesis, ENS Lyon, 2017 (tel-01534090) | to nearest | yes | no | generic bounds relative to the operands (verified: Theorems 3.3.2–3.4.5) |
| Boldo, Joldes, Muller, Popescu, *Formal verification of a floating-point expansion renormalization algorithm*, ITP 2017 (hal-01512417) | to nearest | yes (renormalization, levels 1–2) | Coq/Flocq (code not found) | the only generic-k formal proof found; 554 lines of statements, 3707 of proofs |
| Muller, Rideau, *Formalization of double-word arithmetic…*, ACM TOMS 48(1), 2022 (hal-02972245) | to nearest | no (k = 2) | Coq/Flocq | about 19 300 lines for two limbs (verified with the archive) |
| Boldo, Graillat, Muller, *On the robustness of the 2Sum and Fast2Sum algorithms*, ACM TOMS 44(1), 2017 (ensl-01310023) | any monotone, radix 2 | building blocks | no | when an error under rounding upward is a number (Lemma 2.6: not when the smaller operand is positive and far below); 2Sum's accuracy (verified: Lemmas 2.4–2.6, Theorems 3.1, 4.1) |
| Note on FastTwoSum with directed roundings (hal-03798376 v10; its authors as listed there) | any faithful | building block | Coq for one shared rounding, FLT | Fast2Sum's error within $2u^2\|a + b\|$, tight for rounding upward (verified: Theorem 1) |
| Graillat, Jézéquel, *Tight interval inclusions with compensated algorithms*, IEEE TC 69(12), 2020 (hal-01963634) | upward/downward | building blocks | no | under rounding upward the computed error term is an upper bound of the true one (verified: Propositions 3.1–3.6) |
| Rivera, Franchetti, Püschel, *An interval compiler for sound floating-point computations*, CGO 2021 | upward only | no (k = 2) | no | round-up double-word intervals: soundness only, no width bound (verified: Figure 6, Lemma 1) |
| Yang et al., arXiv 2404.05948 | to nearest; a directed variant | no (k = 2) | no | AccurateDWPlusDW's bound (Theorem 3.5) fails under directed rounding without modification (verified: v1, v2) |
| Muller, Popescu, Tang, *A new multiplication algorithm for extended precision using floating-point expansions*, ARITH-23, 2016 (hal-01298195) | to nearest | yes | no | a generic product with a bound and its cost (verified: Propositions 3.5, 3.7) |
| Fabiano, Muller, Picot, *Algorithms for triple-word arithmetic*, IEEE TC 68(11), 2019 (hal-01869009) | to nearest | no (k = 3) | no | per-k networks and bounds (verified) |
| Hida, Li, Bailey, *Algorithms for quad-double precision floating point arithmetic*, ARITH-15, 2001 | to nearest (ties to even) | no (k = 2, 4) | no; proofs incomplete | per-k networks (verified partially: the preprint) |
| Rump, *Fast and parallel interval arithmetic*, BIT 39(3), 1999 | centre to nearest, radius upward | vectors, matrices | no | midpoint-radius arithmetic with the $\eta$ term in products (verified: Theorem 2.4, Algorithms 3.1–3.4) |
| van der Hoeven, *Ball arithmetic*, 2009 (hal-00432152) | centre to nearest, radius upward; a variant all upward | — | no | the all-upward centre's error bound, §4.2 equation (17) (verified: §3.2, §4.2) |
| Johansson, *Arb: efficient arbitrary-precision midpoint-radius interval arithmetic*, IEEE TC 66(8), 2017 (arXiv 1611.02831) | midpoint at p bits, radius upward | — | no | the radius type and its rounding (verified: §3.2, §4, §5.1) |
| Nguyen, Graillat, Lamotte, extended precision under rounding toward zero, 2008 | toward zero | no (k = 2) | no | double-word algorithms under a directed rounding (verified: Theorems 1–4 of the conference paper) |

## 12. How to rerun

From this directory (Python 3, a C++20 compiler):

```sh
python3 py/sanity.py                                  # the k = 2 identities and quick checks
c++ -std=c++20 -O2 -pthread -o cpp/exhaustive cpp/exhaustive.cpp
python3 py/crosscheck.py cpp/exhaustive 3000          # C++ and Python agree
for g in k2 k3 k4; do sh cpp/run_exhaustive.sh 56 $g; done   # the exhaustive runs, into cpp/results/ (about an hour on 56 threads)
python3 py/sample.py --n 2000 --procs 48 --ks 2,3,4   # binary64 samples
python3 py/gen_cpp.py > cpp/gen_unrolled.hpp          # the traced C++
clang++ -std=c++20 -O3 -DNDEBUG -ffp-contract=off -frounding-math -I../../include cpp/timing.cpp -o /tmp/timing   # with the include/ of 0.6.0 or earlier
# the Rocq sample: copy rocq/ as proofs/upk/ in a checkout, then from proofs/upk/ (Rocq 9.0.1, Flocq 4.2.2):
#   sh build.sh lib && sh build.sh && sh build.sh audit
```

Section 13's measurements (the same build of `cpp/exhaustive`):

```sh
python3 py/mulfix.py                                  # identities, operation counts, inlined term sizes
sh cpp/run_exhaustive.sh 96 mulfix                    # hybrids, variants, identities (about an hour on 96 threads)
sh cpp/run_exhaustive.sh 96 passes                    # the fallback's passes (about half an hour on 96 threads)
python3 py/sample_mul.py --n 2000 --procs 16 --ks 2,3,4 --flags 1,9,17,21 > results/sample_mul_k234.txt
python3 py/sample_mul.py --n 300 --procs 16 --ks 5,6,8 --flags 1,9,17,21 > results/sample_mul_k568.txt
python3 py/sample_mul.py --n 2000 --procs 16 --ks 4 --flags 1,3,5,7,17,21 > results/sample_mul_k4_flags.txt
```

Section 14's checks (exact arithmetic; each script exits with status 1 if a stated value is not
reproduced):

```sh
python3 py/w1/cex3.py                                 # the k = 3 family, p = 8, 11, 24, 53, two scales
python3 py/w1/cex4.py                                 # the k = 4 family, the same, and qadd_accurate
python3 py/w1/excess_source.py                        # where the excess comes from
python3 py/w1/bottom_exact.py families                # the repair tried, on the families
python3 py/w1/bottom_exact.py 1 8 20000               # and on random deep cancellations (seed, p, cases)
python3 py/w1/check_P.py 1 3 20000                    # the hypothesis P_hyp of UpkPasses.v (seed, p, cases per k)
python3 py/w1/check_P.py 2 8 10000
python3 py/w1/counterexamples.py                      # every counterexample, checked exactly (--hw cpp/b64check: on the hardware)
python3 py/w1/mechanism.py > results/w1/mechanism.txt # where the excess comes from; why k = 2 escapes
python3 py/w1/full_ops.py                             # the operation count of the variant full
c++ -std=c++20 -O2 -pthread -o cpp/wide cpp/wide.cpp
python3 py/w1/wide_crosscheck.py cpp/wide             # wide.cpp against the Python model
sh cpp/run_wide.sh 80                                 # the exhaustive runs of 14.4, into results/w1 (about 3 hours on 80 threads)
sh py/w1/run_samples.sh 16                            # the searches in larger precisions (about an hour on 16 processes)
```

Section 15's checks (exact arithmetic; exit status 1 if any claim fails):

```sh
python3 py/p1/check_levels.py 1 2 20000 8 > results/p1/levels_p2.txt   # seed, p, cases per (k, m), largest k
python3 py/p1/check_levels.py 2 3 20000 8 > results/p1/levels_p3.txt
python3 py/p1/check_levels.py 3 4 20000 8 > results/p1/levels_p4.txt
python3 py/p1/check_levels.py 4 8 10000 8 > results/p1/levels_p8.txt
```

Section 16's checks (exact arithmetic; exit status 1 if any claim fails), and the runs of `wide.cpp`
with $B = 0$ (one shown; the first line of each `results/w2/n_*.txt` gives its run's arguments, all on
48 threads):

```sh
for p in 2 3 5 8 11 24; do python3 py/w2/check_excess.py 11 $p 20000 6 > results/w2/excess_p$p.txt; done
python3 py/w2/check_excess.py 11 4 20000 8 > results/w2/excess_p4.txt   # seed, p, cases per k, largest k
c++ -std=c++20 -O2 -pthread -DUPK_BLOW=0 -o cpp/wide0 cpp/wide.cpp
cpp/wide0 sum 4 -18 3 2 -8 0 48 1 -18 > results/w2/n_k3_p4_m2_B0.txt    # about 4 minutes
```

Section 17's checks (exact arithmetic, one thread; `claims.py` exits with status 1 if a claim fails,
as it does at $p = 5$, outside the proof's hypotheses):

```sh
python3 py/w3/net.py                                                  # the network = mulfix.mul_kv
for k in 3 4; do
  for pe in "5 -30" "7 -40" "8 -60" "11 -60" "24 -149" "53 -1074"; do set -- $pe
    python3 py/w3/claims.py $1 $2 $k 20000 1 > results/w3/claims_k${k}_p$1.txt   # p, emin, k, pairs, seed
  done
  for pe in "53 -1074" "24 -149" "11 -60"; do set -- $pe
    python3 py/w3/threshold.py tiny $1 $2 $k -3 4 > results/w3/tiny_k${k}_p$1.txt  # heads 2^-3 .. 2^4
  done
  for pe in "53 -1074" "11 -60"; do set -- $pe
    python3 py/w3/threshold.py binades $1 $2 $k 20000 -12 12 1 > results/w3/binades_k${k}_p$1.txt
  done
  for pe in "5 -30" "7 -40" "8 -60" "11 -60" "24 -149" "53 -1074"; do set -- $pe
    python3 py/w3/limbs.py $1 $2 $k -3 4 20000 1 > results/w3/limbs_k${k}_p$1.txt  # the limb condition
  done
done
python3 py/w3/generic_k.py > results/w3/generic_k.txt                 # false from k = 6
```

## 13. After the probe: the product's accuracy and the fallback's passes

Added for the design page of the four-limb type (`docs/developer/design/upward-k.md`), with the same
labels as above. Two questions the probe left open: why its generic product is up to 1.8 times less
accurate than the experimental `qmul` ([The product](#7-the-product)), and how many renormalization
passes the sum's fallback needs ([The invariant](#3-the-invariant)). The exhaustive runs were made
on a Linux machine with two AMD EPYC 7452 (96 threads), files in `results/exhaustive/`.

### 13.1 Where the generic product loses accuracy

*Measured.* The worst case of the exhaustive run at k = 4, $p = 3$ (`results/exhaustive/k4_p3_mul.txt`):
$x = (1.25, -0.21875, -0.02734375, -0.00341796875)$, $y = (1.25, -0.21875, -0.015625,
-0.00146484375)$. `mul_k` returns $(1.25, -0.21875, 0, 0)$; the exact product rounded upward limb
by limb is $(1.25, -0.21875, -0.015625, -0.00085\ldots)$: the last two limbs are lost, an excess of
$67u^4|v|$. A trace of every rounding (the model, `py/mulfix.py`) shows two places:

1. *Level 2* (the last level gathered exactly at k = 4): `mul_k` gathers every term that is at most
   zero first ($p_0q_2$, $p_2q_0$, the errors of level 1's products, the carries) and the positive
   $p_1q_1$ last, so its partial sums reach $-0.14$ before $p_1q_1$ cancels them, and the errors it
   carries to level 3 are the rounding errors of those large partial sums.
2. *Level 3* (the last level, summed rounded upward): `mul_k` sums the errors and carries first and
   the chain of fused products last; here the chain is positive, so partial sums as large as
   $-0.047$ are rounded before it cancels them, and the level loses about $0.012$.

`qmul` sums the products of a level first, the errors apart, and combines the two; and it sums the
last level from its chains up. To see which difference matters, `cpp/hybrid.hpp` builds every
mixture at k = 4: each of three parts (the gathering of level 2, the sum of level 3, the
renormalization) taken from `qmul` or from `mul_k`. Exhaustively at $p = 3$ ($5.9\cdot10^{9}$ pairs,
the $3.0\cdot10^{9}$ lane cases of the interval product: the first lane, both operands of nonnegative
value with tails $\le 0$, and its mirror), the worst $E/(u^4|v|)$ for $|v| \ge 2^{e_{\min} + 5p}$
(`results/exhaustive/k4_p3_hyb_*.txt`):

| level 2 | level 3 | renormalization | first lane | mirror lane |
|---|---|---|---|---|
| `qmul` | `qmul` | `qmul` (this is `qmul`) | 37.67 | 37.34 |
| `mul_k` | `qmul` | `qmul` | 53.74 | 45.14 |
| `qmul` | `mul_k` | `qmul` | 45.01 | 33.09 |
| `mul_k` | `mul_k` | `qmul` | 66.99 | 43.97 |
| any | any | `mul_k` | the same as with `qmul`'s, row by row | |

The identities (the hybrid of `qmul`'s parts is `qmul`, of `mul_k`'s parts `mul_k`, on the lane
cases of every third first operand) are checked by the mode `same` (`results/exhaustive/k4_p3_same.txt`). So the gathering of level
$k - 2$ and the sum of level $k - 1$ both cost accuracy, and the renormalization none.

### 13.2 The repair, for every k

`mul_kv(P, Q, flags)` (`py/mulfix.py`, and `cpp/mulv.hpp` in C++) is `mul_k` with five switchable
changes; flags 0 is `mul_k` (*measured*: on every lane case at k = 2, 3 and every third first operand
at k = 4, mode `same`; and 1000 random binary64 cases at k = 2 to 6, `mulfix.py`):

- 1, ORDER: levels $1..k-2$ gathered as `qmul` does: the products by a head (at most zero in both
  lanes) by `two_sum_nonpos`, then the products of two tails by `two_sum3` (levels up to $k - 3$) or
  `two_sum` (level $k - 2$); apart, the errors and carries by `two_sum_nonpos`; then the two sums;
- 2, TREE: the last level as a balanced tree;
- 4, SPLIT: the chain cut in two, level $k - 1$'s products alone (`qmul`'s $c_3$, $c_4$);
- 8, CHAINFIRST: the last level from left to right in the order chain, errors, carries;
- 16, PAIRS: the last level as `qmul` sums it, the chain first, then errors and carries from the end
  of their list, two at a time.

Worst $E/(u^k|v|)$, first lane / mirror lane (*measured*; exhaustive: `results/exhaustive/k*_gen_*.txt`;
binary64: `py/sample_mul.py`, 2000 pairs per class at k = 2, 3, 4 and 300 at k = 5, 6, 8, the six
classes of `sample.py`, the largest over the classes with $|v| \ge 2^{e_{\min} + p(k+1)}$, which
excludes the class near underflow; `results/sample_mul_k234.txt`, `results/sample_mul_k568.txt`):

| k, measure | `mul_k` (0) | ORDER (1) | ORDER, TREE (3) | ORDER, SPLIT (5) | ORDER, TREE, SPLIT (7) | **ORDER, CHAINFIRST (9)** | ORDER, PAIRS (17) | ORDER, SPLIT, PAIRS (21) | `qmul` |
|---|---|---|---|---|---|---|---|---|---|
| 2, binary64 | 13.3 / 10.9 | the same | | | | the same | the same | the same | – |
| 3, exhaustive $p = 3$ | 18.96 / 14.22 | 18.96 / 14.22 | | | | **13.23 / 14.22** | 14.16 / 14.22 | 14.48 / 14.25 | – |
| 3, exhaustive $p = 4$ | 28.5 / 27.84 | | | | | 28.5 / 27.16 | | | – |
| 3, binary64 | 23.2 / 37.0 | 23.2 / 37.0 | | | | 18.2 / 32.1 | 17.5 / 32.1 | 18.2 / 32.1 | – |
| 4, exhaustive $p = 3$ | 66.99 / 43.97 | 45.01 / 33.09 | 57.75 / 37.23 | 63.17 / 36.14 | 57.07 / 38.19 | **35.58 / 32.94** | 44.99 / 35.39 | 45.37 / 38.04 | 37.67 / 37.34 |
| 4, binary64 | 81.3 / 111 | 48.9 / 111 | 57.3 / 86.8 | 80.8 / 111 | 57.3 / 86.8 | **38.7 / 65.7** | 38.7 / 65.7 | 38.7 / 70.6 | 38.7 / 70.6 |
| 5, binary64 | 200 / 236 | 116 / 126 | | | | **58.6 / 94.8** | 58.6 / 94.8 | 58.6 / 103 | – |
| 6, binary64 | 542 / 637 | 174 / 195 | | | | **96.4 / 149** | 118 / 195 | 118 / 195 | – |
| 8, binary64 | $1.29\cdot10^{4}$ / $1.73\cdot10^{4}$ | 640 / 871 | | | | **331 / 683** | 331 / 683 | 331 / 683 | – |

(Also measured exhaustively at k = 4: TREE alone (2) 65.82 / 45.14, SPLIT alone (4) 75.63 / 45.14,
TREE and SPLIT (6) 63.96 / 45.14, CHAINFIRST alone (8) 48.87 / 43.97. The binary64 cells of flags 3,
5 and 7 are from `results/sample_mul_k4_flags.txt`, a run on the same operands: the samples' seeds
depend on the seed, k, the class and the chunk only. The worst values do not depend on the number of
threads; the operands a run prints for its worst case are one of those that reach it, and by ties
can differ from one run to another.) At k = 4 the repaired products are not `qmul` bit for bit: of
the $3.3\cdot10^{8}$ lane cases of the mode `same` (every third first operand), flags 9 differs from
`qmul` in $7.3\cdot10^{7}$, 17 in $4.0\cdot10^{7}$, 21 in $2.6\cdot10^{7}$; at k = 2 every one of
them has `pair_mul`'s values on every lane case ($3.3\cdot10^{8}$ at $p = 5$).

Every result of every run was an upper bound with numbers of the format, later limbs $\le 0$ and the
last pair upper-normalized, and none failed the invariant (the products' networks were canonical on
every result, exhaustive and binary64).

**The repair adopted: flags 9, ORDER and CHAINFIRST** (`mulfix.REPAIRED`). It is at least as
accurate as `qmul` in every measurement at k = 4, as accurate as PAIRS or more but at k = 3's first
lane in binary64 (18.2 against 17.5), never less accurate than `mul_k` (at k = 3, $p = 4$ the worst
case is the same for both: 28.5, the same operands, each with two significant limbs), and its last
level is one sum from left to right. Operations
per lane (*measured*, `mulfix.py`): 9, 40, 111, 249, 466, 1197 at k = 2, 3, 4, 5, 6, 8, against
`mul_k`'s 9, 40, 110, 239, 442, 1130 and `qmul`'s 108; at k = 2 it has `pair_mul`'s operations and
values, the last sum's two operands in the other order (*measured* on every lane case at $p = 5$ and
in `mulfix.py`).
*Argued*: in both changes terms of opposite signs meet before the partial sums grow, and under
rounding upward each rounding error is at most an ulp of the partial sum it rounds.

**The per-k link** ([section 6](#6-the-per-k-link)): the term with every intermediate result
inlined, the measure that governed the time of the link by conversion (*measured*, `mulfix.py`):

| k | sum, $m = k - 1$ | `mul_k` | repaired product | `qmul` |
|---|---|---|---|---|
| 2 | $1.9\cdot10^{3}$ | 61 | 61 | – |
| 3 | $4.2\cdot10^{5}$ | $7.6\cdot10^{3}$ | $7.6\cdot10^{3}$ | – |
| 4 | $1.4\cdot10^{8}$ | $2.7\cdot10^{7}$ | $1.6\cdot10^{7}$ | $1.6\cdot10^{6}$ |
| 5 | $4.6\cdot10^{10}$ | $5.6\cdot10^{11}$ | $3.8\cdot10^{11}$ | – |

So at k = 4 the repaired product's link should cost about a tenth of the sum's 96 s (*argued*), and
from k = 5 on neither is in reach by conversion.

### 13.3 The fallback's passes

For every result of `add_k` ($m = k - 1$) that fails the invariant, the mode `passes` renormalizes
until it holds and records the passes, the pairs failing before and after each pass, and the
four-limb design's F-A (one pass, then the two-limb normalization) on the same results
(*measured*, `results/exhaustive/k*_passes_*.txt`):

| k, format | results | not canonical | passes needed: 1, 2, 3, 4 | passes that left the first pair failing | failing pairs, before → after a pass | F-A: two-limb path; its worst $E/(u^k\|v\|)$ |
|---|---|---|---|---|---|---|
| 3, $p = 3$, $e_{\min} = -14$ | $1.9\cdot10^{8}$ | 231 348 | 231 348 | 0 | {0} → none: 231 348 | 0; – |
| 3, $p = 4$, $e_{\min} = -18$ | $2.0\cdot10^{10}$ | 5 952 232 | 5 952 232 | 0 | {0} → none: 5 952 232 | 0; – |
| 4, $p = 3$, $e_{\min} = -16$ | $5.9\cdot10^{9}$ | 24 000 916 | 22 595 834; 1 405 082 | 1 405 082 | {0} → none: 24 000 916; {0} → {0}: 1 405 082 | 1 405 082; 0 |
| 5, $p = 2$, $e_{\min} = -16$ | $3.1\cdot10^{9}$ | 37 644 312 | 33 207 352; 3 483 180; 953 780 | 5 390 740 | {0} → none: 37 644 312; {0} → {0}: 5 390 740 | 4 436 960; 25.9 |
| 6, $p = 2$, $e_{\min} = -16$ | $6.9\cdot10^{9}$ | 126 054 596 | 112 227 392; 10 544 308; 2 479 178; 803 718 | 17 913 818 | {0} → none: 126 054 596; {0} → {0}: 17 913 818 | 13 827 204; 0 |

(The formats and head ranges are those of [Constants](#4-constants) for k = 3, 4: $[2^{-1}, 2^2)$
and $[2^{-1}, 2^1)$; at k = 5, 6, $p = 2$, $e_{\min} = -16$, heads in $[2^{-1}, 2^1)$, k = 6 on every
second first operand.) The excess after the passes, on the results that needed them, where
$|v| \ge 2^{e_{\min} + p(k+1)}$: none at k = 3, 4 and 6 (those results are deep cancellations whose
exact value fits in the k limbs); at k = 5 up to $25.9u^5|v|$ (103 614 cases above $8u^5|v|$), at a
precision of 2 bits, far below any minimum precision a width bound could have. Relative to the
operands, the passes' results stay within $0.96u^5(|x| + |y|)$ at k = 5 and $0.99u^6(|x| + |y|)$
at k = 6; F-A's within $1.98u^5(|x| + |y|)$ and $8.03u^6(|x| + |y|)$. Relative to $|v|$, F-A's
worst is the passes' (25.9 at k = 5, 0 at k = 6): in these formats of two bits F-A's two-limb path
loses little, and the evidence against F-A from k = 5 on is the binary64 samples of
[section 3](#3-the-invariant), where it loses all but two limbs. With
$m = k - 2$ at k = 4 (one level fewer gathered exactly, `results/exhaustive/k4_p3_passes_m2.txt`):
23 823 940 results not canonical, 23 664 130 made canonical by one pass and 159 810 by two, again only
the first pair failing, and no excess after the passes where $|v| \ge 2^{e_{\min} + 5p}$.

So $k - 2$ passes sufficed on every result, and only the first pair $(z_0, z_1)$ ever failed, before
and after a pass. The argument the probe suggested above ([section 3](#3-the-invariant)), "each pass
fixes at least the topmost failing pair", is **false**: every result that needed a second pass had
its first pair still failing after the first. *Argued*, consistent with the runs: a pass that fails
lowers the head by at least one ulp (its vector sum of the later limbs is at most $z_1$, and
$z_0 + z_1 \le \mathrm{pred}(z_0)$ when the pair fails), the head stays at least $\mathrm{RU}$ of the
value, and what remains above it is rounding errors of the vector sum, which shrink by a factor of
about $(k - 2)u$ per pass. Not proved: the design page makes it a lemma of the width-bound stage.
*Added in step W1*: the passes are proved exact, and $k - 2$ of them proved enough under a
hypothesis on the network's result; the argument above is replaced by a simpler one: a pass that
fails shifts the limbs and adds a trailing zero ([section 14.3](#143-the-passes-proved)).

## 14. Step W1: the width claim relative to the result, and the passes

Added in step W1 of the work breakdown of `docs/developer/design/upward-k.md`, with the same labels.
Three results: the design's stage-2 claim for the sum, within $A_k u^k|v| + B_k\eta$ of the exact
bound $v$, is **false** at k = 3 and 4 (and 5, 6), as soon as the operands cancel by more than
their first level; the fallback's passes are proved exact, and enough, under a hypothesis on the
network's result that is measured, not proved; and the claims that do hold are measured without the
filter that hid this (14.4).

### 14.1 The counterexamples

*Measured*, exactly (the reference model `py/upk.py`; `py/w1/cex3.py`, `py/w1/cex4.py`, the
families in `py/w1/cex_families.py`). For every precision $p \ge 8$, with $P = 2^p$ and $a =
2^{p-1} + 47$, both operands canonical:

| k | $x$ | $y$ | $v = \sum x + \sum y$ | the guarded sum ($m = k - 1$) | $E/\lvert v\rvert$ |
|---|---|---|---|---|---|
| 3 | $-a2^{-p}$, $-(2 + \tfrac{51}{64})2^{-2p}$, $-(P - 17)2^{-4p-2}$ | $(a + 1)2^{-p}$, $-(P - 3)2^{-2p}$, $-(\tfrac{13}{64}P - \tfrac14)2^{-3p}$ | $17 \cdot 2^{-4p-2}$ | $(5 \cdot 2^{-4p}, 0, 0)$, value $20 \cdot 2^{-4p-2}$ | 3/17 |
| 4 | $-a2^{-p}$, $-(2 + \tfrac{51}{64})2^{-2p}$, $-(P + 4)2^{-4p-3}$, $-(P - 17)2^{-5p-3}$ | $(a + 1)2^{-p}$, $-(P - 3)2^{-2p}$, $-(\tfrac{13}{64}P - \tfrac14)2^{-3p}$, $-(P - 5)2^{-4p-3}$ | $17 \cdot 2^{-5p-3}$ | $(3 \cdot 2^{-5p}, 0, 0, 0)$, value $24 \cdot 2^{-5p-3}$ | 7/17 |

At $p = 8$ (any $e_{\min} \le -92$), written out:

- k = 3: $x = (-175 \cdot 2^{-8}, -179 \cdot 2^{-22}, -239 \cdot 2^{-34})$, $y = (11 \cdot 2^{-4},
  -253 \cdot 2^{-16}, -207 \cdot 2^{-26})$, $v = 17 \cdot 2^{-34}$. The network gives $(2^{-24},
  -251 \cdot 2^{-32}, 0)$, not canonical; one pass gives $(5 \cdot 2^{-32}, 0, 0)$, value $20 \cdot
  2^{-34}$.
- k = 4: $x = (-175 \cdot 2^{-8}, -179 \cdot 2^{-22}, -65 \cdot 2^{-33}, -239 \cdot 2^{-43})$, $y =
  (11 \cdot 2^{-4}, -253 \cdot 2^{-16}, -207 \cdot 2^{-26}, -251 \cdot 2^{-35})$, $v = 17 \cdot
  2^{-43}$. The network gives $(2^{-24}, -255 \cdot 2^{-32}, -253 \cdot 2^{-40}, 0)$; two passes give
  $(3 \cdot 2^{-40}, 0, 0, 0)$, value $24 \cdot 2^{-43}$.

In binary64 ($p = 53$, far from underflow and from overflow; the same at the scale $2^{600}$):

- k = 3: $x$ = (`-0x1.000000000002fp-1`, `-0x1.66p-105`, `-0x1.fffffffffffefp-162`), $y$ =
  (`0x1.0000000000030p-1`, `-0x1.ffffffffffffdp-54`, `-0x1.9ffffffffffffp-109`); $v$ = `0x1.1p-210`;
  the result (`0x1.4p-210`, 0, 0).
- k = 4: $x$ = (`-0x1.000000000002fp-1`, `-0x1.66p-105`, `-0x1.0000000000002p-162`,
  `-0x1.fffffffffffefp-216`), $y$ = (`0x1.0000000000030p-1`, `-0x1.ffffffffffffdp-54`,
  `-0x1.9ffffffffffffp-109`, `-0x1.ffffffffffffbp-163`); $v$ = `0x1.1p-264`; the result
  (`0x1.8p-264`, 0, 0, 0).

The experimental four-limb `qadd_accurate`, guarded the same way, gives the same result at k = 4.
Relative to the operands the excess is small: $0.75u^4(|x| + |y|)$ at k = 3 and $0.88u^5(|x| +
|y|)$ at k = 4 in binary64.

**A second family, where the excess is a large multiple of $v$** (*measured*,
`py/w1/counterexamples.py`, the cases `ones3` and `ones4`). With $U = 2^p$, times any power of
two (checked at $p = 2$ to 4, 8, 11, 24 and 53):

| k | $x$ | $y$ | $v$ | the guarded sum | $E/\lvert v\rvert$ |
|---|---|---|---|---|---|
| 3 | $(U-1)U^4$, $-(U-1)U^2$, $-(U-1)$ | $-(U-2)U^4$, $-(U-1)U^3$, $-(U-1)U$ | 1 | $(U, 0, 0)$ | $2^p - 1$ |
| 4 | $(U-1)U^8$, $-(U-1)U^4$, $-(U-1)U^3$, $-(U-1)U^2$ | $-(U-2)U^8$, $-(U-1)U^7$, $-(U-1)U^6$, $-(U-1)U^5$ | $U^2$ | $(U^4, 0, 0, 0)$ | $2^{2p} - 1$ |

The smallest, k = 3 at $p = 3$: $x = (28672, -448, -7)$, $y = (-24576, -3584, -56)$, $v = 1$, the
result $(8, 0, 0)$. The worst $E/|v|$ of the exhaustive runs of 14.4 is this family's value
$2^{(k-2)p} - 1$ wherever the enumeration contains it: k = 3 at $p = 2$, 3, 4; k = 4 at $p = 2$,
3; and k = 5, 6 at $p = 2$ (63 and 255). In binary64 $E/|v|$ is $2^{53} - 1$ at k = 3 and $2^{106} - 1$ at k = 4. The
script checks every case exactly with `py/upk.py` (the operands canonical, the result, the path,
every rounding's argument far from underflow; exit 1 on a mismatch), at $p = 3$, 8, 11, 24 and in
binary64 at three scales, with the family above and cases of a cancellation of only one or two
levels where $E \ge u^{k-1}|v|/8$. With `--hw` it runs the binary64 cases through
`cpp/b64check.cpp` (the networks in C++, on the hardware, rounding upward): on an Apple M3 Max the
results agree limb by limb.

*Not done*: a check in Rocq by computation. The real model is not
executable, and a computable copy of it would be a second transcription, not linked to the proved
definitions; evaluating the Rocq definitions on these reals means about 30 rounding lemmas at
k = 3, one per operation.

### 14.2 Where the excess comes from

*Machine-checked* (`UpkPasses.levels_exact`, below): with $m \ge k - 1$ the levels $1..k-1$ of the
sum are gathered exactly under any cancellation; the only rounding of the levels is the last one,
`rusum_left L`, the sum of the bottom level's terms rounded upward. *Measured*
(`py/w1/excess_source.py`): in the counterexamples that rounding is the whole excess; the heads'
cascade, the head step, the renormalization and the passes add nothing. The bottom level's terms
are errors of the levels above, of the order of $u^k|x|$; rounding their sum upward costs up to an
ulp of its partial sums, of the order of $u^{k+1}(|x| + |y|)$, whatever $v$ is. So as soon as
the heads cancel and $|v|$ falls below $u(|x| + |y|)$, the excess is no longer bounded by a
multiple of $u^k|v|$: at a cancellation of d levels it reaches about $u^{1-d} \cdot u^k|v|$ (14.4),
and with operands built for it, a multiple of $|v|$ (the second family above). *Measured*
(`py/w1/mechanism.py`, `results/w1/mechanism.txt`): in both families the heads' sum is exact, the
levels above the bottom one are exact, and the excess is the bottom level's rounding error.

**Why k = 2 escapes** (*argued*, and *measured* by the same script on 3000 random cancellations per
depth). A cancellation below the heads makes the heads' sum exact (Sterbenz) and its cascade terms
zero. At k = 2 the bottom level then holds one nonzero term, the tails' exact error, and nothing is
rounded below the cancellation (in every case traced, no rounded level held two nonzero terms). From
k = 3 the bottom level holds $E_{k-1}$ and the carry of gathering $S_{k-1} + E_{k-2}$, two nonzero
terms, and their rounded sum can lose an ulp of order $u^{k+1}(|x| + |y|)$. The proved two-limb
bound $64u^2|v| + 16\eta$ is consistent with every run of 14.4.

**Why the earlier runs missed it.** The exhaustive formats are small: $e_{\min}$ only about $p(k + 1)$
bits below the heads. Their filter "far from underflow", $|v| \ge 2^{e_{\min} + p(k+1)}$, removed
nearly every cancellation of one level or more, and the excess of those that remained went into the
"all" column's $\eta$ term. The binary64 classes of `py/sample.py` draw random tails, for which the
bottom level's rounding is rarely large (at a cancellation of one level, the random walks of
`mechanism.py` round a level inexactly in about one case in ten); the directed searches of
`py/w1/b64_sample.py` find it at once. The design's measurements of the passes used the same filter.

**A repair tried, and one that works** (*measured* only, `py/w1/bottom_exact.py`; nothing designed
or proved). Gathering the bottom level exactly too (`bottom_exact`: its sum and its errors given to
the renormalization) does not help: the list renormalized then has exactly the value $v$, but the
renormalization's vector sums run from the bottom up and round the low terms before they meet the
cancellation at the top, with the same loss (3/17 and 7/17 on the families, the same worst cases on
the random ones). Renormalizing that exact list by full passes, every error kept, until it is
canonical, and only then keeping its first k limbs (`full`) gives no excess on the families and at
most $1.88u^k|v|$ on every random case (k = 3, 4, 5; $p = 4$, 8, 53), with at most 3, 5 and 6 full
passes at k = 3, 4, 5 ($p = 4$) on lists of $3k - 2$ terms; no pass was inexact. Its cost
is a loop of passes of variable length, which the branch-free networks avoid.

### 14.3 The passes proved

*Machine-checked* for every k (`rocq/UpkPasses.v`, 786 lines; the rocq README lists the statements;
built and audited with the other files: `sh build.sh` exit 0, `sh build.sh audit` printing the same
four allowed axioms for each of the 32 main theorems). A pass is the renormalization
`renorm two_sum z k` the fallback repeats. On a list with the invariant `inv` (every limb a number
of the format, the tail $z_1, \ldots$ canonical with $z_1 \le 0$, and the head a multiple of
$\mathrm{ulp}(z_1)$):

- a pass is **exact**: it keeps the value (`pass_step`). The error of the head's sum, $d = z_0 + z_1 -
  \mathrm{RU}(z_0 + z_1)$, is a multiple of $\mathrm{ulp}(z_1)$ with $|d| \le |z_1|$, so a number of
  the format, and the carries below it are exact too (`RU_head_err`, `carry_chain`);
- its result is canonical, or it is a shift: $z_0 + z_1$ is a number of the format and the result is
  $(z_0 + z_1, z_2, \ldots, z_{k-1}, 0)$, again with the invariant and one more trailing zero
  (`pass_step`);
- so with at most n limbs of the tail before its trailing zeros, n passes are enough and the
  two-limb fallback is never reached (`passes_suffice`); for the guarded sum, at most $k - 2$ passes,
  no change of value, no two-limb path, **if** the network's result satisfies `P_hyp`: it is
  canonical, or it has the invariant and its last limb is 0 (`gadd_from_P`).

*Measured, not proved*: `P_hyp` on the network's results (`py/w1/check_P.py`: 20 000 deep or random
cases per k at $p = 3$ and 10 000 at $p = 8$, k = 3 to 6; 38% to 56% of the results not canonical,
none failing `P_hyp`, passes needed at most $k - 2$; and every case of the exhaustive runs of 14.4,
$2.0\cdot10^{11}$ at k = 3 to 6, none failing it, none reaching the two-limb path). *Argued*, the obstacle to a proof: the
hypothesis is a property of the network's levels, not of the renormalization alone (on arbitrary
lists of numbers $\le 0$ the renormalization's result is not canonical about once in five), and the
network's renormalization rounds twice in its vector sum (at k = 3, $V = \mathrm{RU}(g +
\mathrm{RU}(t_2 + t_3))$), so the errors below its head can reach nearly $-2\,\mathrm{ulp}(V)$, outside
the one-ulp window the passes' argument uses. A proof needs bounds on the magnitudes of the levels
($g$ against $t_2 + t_3$, and so on down): the "magnitude invariant" of the W1 row. *Added in
step P1*: proved in the library for every k >= 3 under $p \ge 4$ and $2k + 1 \le 2^p$, by such
bounds ([section 15](#15-step-p1-p_hyp-proved-under-two-hypotheses-on-the-precision)).

### 14.4 The claims that hold, measured without the filter

*Measured*, exactly. Exhaustive runs: `cpp/wide.cpp` (the networks of `cpp/toy.hpp`, every rounding's
exact argument recorded), driven by `cpp/run_wide.sh`, on 80 threads of a Linux machine with two AMD
EPYC 7452 (about 3.2 hours in all); results in `results/w1/w_*.txt` and `n_*.txt`. The wide formats
put the heads in $[1, 2)$ and $e_{\min}$ far below, so that every case is far from underflow
whatever its cancellation; the narrow ones (`n_*`, $e_{\min}$ as in section 4) give the $B\eta$
term. "All tails" enumerates every canonical operand of the format ($|y_0| \ge 2^{y_{lo}}$ or 0);
"D" keeps only tails within D binades of the gap below the limb above, "s" every s-th first operand
(restricted enumerations, not exhaustive). Searches in larger precisions: `py/w1/b64_sample.py`
(random, walks along the cancellations, the families, and hill climbing on $E$), driven by
`py/w1/run_samples.sh`, files `results/w1/s_*.txt` and `m_*.txt`. No result failed to be an upper
bound, canonical and of k limbs; no sum reached the two-limb path; no product needed a pass.

$S = |x| + |y|$ (the limbs' magnitudes summed); the depth of a case is $d = \lfloor
\log_2(S/|v|)/p \rfloor$, the number of whole levels its operands cancel; each column is the
largest ratio over the cases, the least constant the claim needs.

**The sum** ($m = k - 1$, guarded), far from underflow:

| k | format | enumeration | cases | $E/(u^kS)$ | $E/(u^k\|v\| + u^{k+1}S)$ | $E/(u^k\|v\|)$, depth 0 | depth 1 | depth 2 | $E/\|v\|$ |
|---|---|---|---|---|---|---|---|---|---|
| 3 | $p = 2$ | all tails | $8.4\cdot10^{8}$ | 3.94 | 3.15 | 3.94 | 4.47 | 17.5 | 3 |
| 3 | $p = 3$ | all tails | $6.3\cdot10^{10}$ | 2.04 | 2.98 | 3.89 | 17.8 | 91.9 | 7 |
| 3 | $p = 4$ | D = 6 | $1.2\cdot10^{10}$ | 2.01 | 3.44 | 3.97 | 38.8 | 430 | 15 |
| 3 | $p = 5$ | D = 5, s = 8 | $3.0\cdot10^{10}$ | 2.00 | 3.55 | 3.96 | 58.0 | 1713 | 7 |
| 3 | $p = 8$, 11, 24, 53 | searches | $4.3\cdot10^{6}$ | 3.72 | 3.87 | 3.99 | $1.7\cdot10^{16}$ ($p = 53$) | | $2^{p} - 1$ |
| 4 | $p = 2$ | D = 8 | $2.1\cdot10^{9}$ | 2.59 | 2.81 | 4.61 | 9.04 | 36.6 | 15 |
| 4 | $p = 3$ | D = 5 | $3.0\cdot10^{10}$ | 2.19 | 6.07 | 5.96 | 40.2 | 187 | 63 |
| 4 | $p = 4$ | D = 4, s = 64 | $2.1\cdot10^{10}$ | 2.00 | 3.70 | 5.69 | 52.9 | 449 | 15 |
| 4 | $p = 8$, 11, 24, 53 | searches | $2.5\cdot10^{6}$ | 1.98 | 6.53 | 4.00 | $2.9\cdot10^{16}$ ($p = 53$) | $8\cdot10^{31}$ | $2^{2p} - 1$ |
| 5 | $p = 2$ | D = 5 | $9.4\cdot10^{9}$ | 2.46 | 3.58 | 4.85 | 11.4 | 47.9 | 63 |
| 6 | $p = 2$ | D = 3 | $6.6\cdot10^{9}$ | 2.47 | 3.71 | 4.90 | 15.7 | 56.4 | 255 |

(The searches' $E/(u^kS)$ is from their random class, where $|v|$ is near $S$; their other
classes are all cancellations. Their $E/|v|$ column is the families' value, checked by
`counterexamples.py`.) Near underflow (`n_k3_p3_m2`, `n_k4_p3_m3`, every case down to $\eta$): with
$B = 16$, $(E - 16\eta)/(u^kS)$ is at most 1.73 at k = 3 and 1.47 at k = 4, and $(E - 16\eta)$
over the mixed term at most 1.88 and 2.60; no case with $v = 0$ has $E > 0$ far from underflow, nor
$E > 16\eta$ anywhere.

At k = 2 (the library's two-limb sums, every tail, $5.5\cdot10^{10}$ cases at $p = 6$, $e_{\min} =
-60$, every second first operand; and $6.9\cdot10^{9}$ at $p = 6$, $e_{\min} = -24$): `add_r`
($m = 0$) at most $5.82u^2|v|$, $m = 1$ at most $3.94u^2|v|$, over all cases and every depth; the
binary64 searches at most 5.78 and 3.85. All within the proved $64u^2|v| + 16\eta$.

**The product** (the two lanes of the interval product, guarded; the probe's `mul_k` and the
repaired product the design adopts, `mul_kv` with flags 9), $E/(u^k|v|)$, first lane / mirror
lane:

| k | format | enumeration | `mul_k` | repaired | its $E/\lvert v\rvert$ |
|---|---|---|---|---|---|
| 2 | $p = 5$, 6 | all tails | 12.1 / 10.4, 13.7 / 12.8 | the same network at k = 2 | 0.012 |
| 2 | binary64 | searches | | 12.99 / 15.39 | |
| 2 | $p = 8$, 11, 24 | full tails | | 13.60 / 13.61 | |
| 3 | $p = 3$ | all tails | 18.96 / 14.22 | 13.23 / 14.22 | 0.028 |
| 3 | $p = 4$ | D = 8 | 27.3 / 27.8 | 18.5 / 27.2 | 0.007 |
| 3 | $p = 5$ | D = 6 | | 21.9 / 39.6 | 0.001 |
| 3 | $p = 8$, 11, 24 | full tails | | 21.11 / 44.22 | |
| 3 | binary64 | searches | 31.30 / 48.93 | 31.46 / 60.69 | |
| 4 | $p = 3$ | D = 6 | 66.99 / 43.97 | 35.6 / 32.9 | 0.009 |
| 4 | $p = 4$ | D = 4, s = 16 | | 50.1 / 56.8 | 0.001 |
| 4 | $p = 8$, 11, 24 | full tails | | 53.81 / 91.08 | |
| 4 | binary64 | searches | 169.4 / 218.4 | 64.32 / 127.1 | |

(The searches: `b64_sample.py` with the generators random, pow2, full (every tail just below the
largest its canonical range allows, the shape of the exhaustive worst cases), climb and climbf (hill
climbing from random and from full seeds); each cell the largest over them, `results/w1/m_*.txt`.
The full-tail rows: the largest over $p = 8$, 11 and 24, 100 000 cases each.) **The binary64 cells
of an earlier version of this table were biased**: a bug in `b64_sample.py` rejected every mirror-lane
draw whose first operand had tails, so that lane saw only operands without tails, and the full and
climbf generators did not exist; the cells above are from the corrected script. The exhaustive rows
were not affected.

Near underflow (`n_k3_p3_mulr`, `n_k4_p3_mulr`): with $B = 16$, the repaired product's $(E -
16\eta)/(u^k|v|)$ is at most 13.95 at k = 3 and 34.8 at k = 4. At k = 2 every value is within the
proved $40u^2|v| + 8\eta$. The exhaustive products' values are the filtered runs' of section 13: the
filter hid nothing there. But the small formats do not reach the product's worst cases: the
searches in larger precisions go about twice as high at k = 4 (127.1 against 56.8), and none of
these values is saturated; they are lower bounds of the constant, not estimates of it.

**Reading, and the candidate claims.** A product of canonical operands cannot cancel: each operand
is within $2u$ of its head, so $|v| \ge (1 - 2u)^2|x_0y_0|$ (*argued*), and every rounding of the
network is relative to $|v|$. A sum cancels, and its bottom level rounds at the scale of the
operands. So:

1. **Sum, relative to the operands**, $E \le A_k u^k(|x| + |y|) + B_k\eta$: holds in every run, $A$
   at most 3.94 at k = 3 ($p = 2$; 3.72 in binary64) and 2.59 at k = 4; $B = 16$ enough. What a user
   gets: an absolute error at the operands' scale, which says nothing relative to the result after
   a cancellation.
2. **Sum, mixed**, $E \le D_k(u^k|v| + u^{k+1}(|x| + |y|)) + B_k\eta$: holds in every run, $D$ at
   most 3.87 at k = 3 and 6.53 at k = 4 (3.71 at k = 5, 6 with $p = 2$); $B = 16$ enough. It
   implies claim 1 (with $A = D(1 + u)$) and claim 3. What a user gets: k limbs of relative
   accuracy when the operands do not cancel by a whole level, and, below that, an error of about
   $u^{k+1}$ of the operands, one limb more than claim 1.
3. **Sum, relative to the result, under a hypothesis on the cancellation**: only for depth 0, that
   is $|v| \ge u(|x| + |y|)$: then $E \le A u^k|v| + B\eta$ with $A$ at most 3.99 at k = 3 and 5.96
   at k = 4 (claim 2 gives $2D$). From depth 1 on no constant holds: the worst grows like
   $u^{-d}$ (17.8, 38.8, 58.0 at depth 1 for $p = 3$, 4, 5; about $2/u$ in binary64). The hypothesis
   is on the operands, not on the result, and a user cannot check it from the interval.
4. **Change the algorithm** (`full`, 14.2): a result-relative claim for every depth, measured within
   $1.88u^k|v|$; but it costs, in the model's counted operations per lane (`py/w1/full_ops.py`),
   1280 at k = 4 with a fixed 5 full passes (the most any case needed), against 129 for the
   network and its test (195 with its two guard passes): 9.9 times, so about 125 ns against the
   12.7 ns measured for the generic interval sum on an Apple M3 Max (*argued*, by proportion). A
   loop that stops at the first canonical list would cost about 340 operations in the usual case of
   one pass, but its length depends on the data, which the generated straight-line code cannot
   express without a branch.
5. **Product, relative to the result**, $E \le A_k u^k|v| + B_k\eta$ (the design's claim): safe in
   its form, since a product cannot cancel. Its constants are not measured, only bounded below:
   for the repaired product $A_3 \ge 61$ and $A_4 \ge 127$ (the binary64 searches, mirror lane),
   with no sign that the searches have saturated; the constant must come from a proof. Near
   underflow $B = 16$ needs $A$ at least 34.8 at k = 4 ($p = 3$). *Added in step W3*: proved at
   k = 3 and 4 with $B = 0$ above a threshold on $|v|$ ($A_3 = 768$, $A_4 = 10752$), false below
   it and false for this network from k = 6; then at every size under a condition on the limbs
   ([section 17](#17-step-w3-the-products-width-bound-proved-at-three-and-four-limbs-under-a-condition-on-the-limbs)).

**What each would cost to prove** (*argued*). Every claim of order $u^k$ for the sum needs
`P_hyp` first (14.3), or else a lemma that a result that is not canonical comes only from a
cancellation of a whole level, because the two-limb path loses about $u^2|z_0|$: about 3 to 5
agent-days for every k, or 1 to 2 for each of k = 3 and 4 by cases. Then claim 1 needs bounds on
each level's terms relative to $S$, with `levels_exact` already proved: 3 to 5 agent-days. Claim 2
adds that the head step's and the renormalization's errors are relative to the result, from the
canonical result's magnitudes (`UpkInvariant`): about one or two days more. Claim 3 is a corollary of
claim 2. Claim 4 needs a design, and a proof of full passes on exact lists of terms, which the
invariant of 14.3 does not cover: 2 to 4 days beyond claim 2's. Claim 5 is the design's W3 (4 to 6
days) plus a lemma that the product's network is canonical (it was on every case measured; not
proved).

## 15. Step P1: `P_hyp` proved, under two hypotheses on the precision

Added in step P1 of the work breakdown, with the same labels. The hypothesis `P_hyp` of 14.3 is
*machine-checked* for the sum's network, in the library rather than in the probe:
`proofs/theories/UpwardKRealPasses.v` (the passes of 14.3 ported to the library's definitions, and
the renormalization of aligned lists) and `proofs/theories/UpwardKRealPassesNet.v` (the network's
levels), in the library's build and its hand audit (`proofs/audit/HandAudit.v`, the four allowed
axioms). The statements are about the library's `UpwardKReal.add_k` and `UpwardKReal.gadd`:

- `add_k_P`: for every k >= 3 and every m, for canonical x and y of k limbs, if $p \ge 4$ and
  $2k + 1 \le 2^p$, then `P_hyp (add_k m x y)`: the result is canonical, or it has the invariant
  of 14.3 and a trailing zero;
- `gadd_k_passes`: under the same hypotheses the guarded sum returns the i-th pass of the network's
  result for some $i \le k - 2$; it is canonical, has the network's value exactly, and the two-limb
  fallback is never reached.

There is no hypothesis on underflow: every bound is an argument on quanta in the format with
gradual underflow. **The two hypotheses on the precision are the proof's, not the network's**, so
this is a *fallback* of the full statement, which has none. They hold in binary32 for
$k \le 2^{23} - 1$ and in binary64 for $k \le 2^{52} - 1$. Where they fail, the measurements find
nothing either (below).

**The proof** (*machine-checked*; the files' headers give the details).

1. *Aligned lists.* A list of terms $l_0, \ldots, l_n$ (numbers of the format, $\le 0$) is aligned
   when each $l_i$ is a multiple of $\mathrm{ulp}(V_{i+1})$, $V_{i+1}$ the vector sum of the terms
   below it. Then the vector sum is the sum rounded up, its errors are aligned again, and
   `renorm two_sum_nonpos` of an aligned list is canonical (`vsum_cr`, `vsum_aligned`,
   `renorm_aligned`).
2. *The levels.* The network's levels $t_1, \ldots, t_k$ are $\le 0$, and below each $t_j$ the sum
   of the lower levels is more than $-(n_j + 4)\,\mathrm{ulp}(t_j)$, with $n_j \le 2j - 1$ the
   errors carried down to it (`gather_lev`, from the heads' cascade `heads_ok` and the operands'
   pairs `zipw_ok`). With $2k + 1 \le 2^p$ that is more than $-2^p\,\mathrm{ulp}(t_j)$, which makes
   the levels aligned (`lev_aligned`).
3. *The head.* $s_0 = \mathrm{RU}(x_0 + y_0)$ is a multiple of $\mathrm{ulp}(t_1)$, since
   $|t_1| < |c_1| + \mathrm{ulp}(x_0) + \mathrm{ulp}(y_0)$ (`head_mult`; this step uses $p \ge 4$).
4. *The top.* So the top `two_sum` $(v, g)$ of $s_0$ and $t_1$ leaves the terms $g, t_2, \ldots,
   t_k$ aligned, with $v$ a multiple of the ulp of their vector sum $V$. If $v + V$ is a number of
   the format, the top sum of the renormalization is exact, its error is 0 and the result has the
   invariant with a trailing zero; otherwise the result is canonical (`top_P`).
5. `gadd_from_P` (14.3) then gives `gadd_k_passes`.

`passes_suffice` of the library takes one hypothesis more than the probe's: at least three limbs,
because the library's test skips the last pair (it is upper-normalized by construction).

**Measured where the hypotheses fail** (`py/p1/check_levels.py`, exact integer arithmetic on
`py/w1/sim.py`; $m \in \{0, 1, k - 2, k - 1\}$, k = 3 to 8; deep cancellations as in
`check_P.py`, a quarter of random pairs; small differences reach the subnormal range). Each case
checks `P_hyp`, step 3's multiple, step 2's bound (with $2^p$) and the alignment of the levels;
the last column is the largest $-(t_{j+1} + \cdots + t_k)/\mathrm{ulp}(t_j)$ met.

| $p$ | Cases | Hypotheses fail in | Failures of any claim | Largest ratio |
|---|---|---|---|---|
| 2 | 460 000 | all ($p < 4$, $2k + 1 > 4$) | 0 | 1.9988 |
| 3 | 460 000 | all ($p < 4$) | 0 | 1.9998 |
| 4 | 460 000 | 80 000 (k = 8: $17 > 16$) | 0 | 1.9998 |
| 8 | 230 000 | none | 0 | 1.9997 |

The exhaustive runs of 14.4 at $p = 2$ and 3, where $p \ge 4$ fails, found no failure of `P_hyp`
either. The sum below a level never reached $-2\,\mathrm{ulp}(t_j)$, far inside the proof's
$-2^p\,\mathrm{ulp}(t_j)$: the count of step 2 is loose. *Argued*: a proof without the hypotheses
would need that bound of 2 ulps, which depends on how the carried errors of one level compare with
each other, not only on their number, and a separate argument for step 3 at $p \le 3$.

## 16. Step W2: the sum's mixed bound proved, for every k >= 3

Added in step W2 of the work breakdown. Claim 2 of 14.4, the *mixed* bound on the guarded sum's
excess, is *machine-checked* in the library for every $k \ge 3$, with $B = 0$:
`proofs/theories/UpwardKRealSumExcess.v`, in the build and the hand audit (the four allowed
axioms). With $u = 2^{-p}$, $v$ = `lsum x + lsum y`, $E$ = `lsum (gadd m x y)` $- v$, and
$|x|$, $|y|$ the magnitudes of the operands' *values* (`Rabs (lsum x)`, not of their heads), for
canonical x and y of $k \ge 3$ limbs and $m \ge k - 1$ (the design's $m = k - 1$ included), under
the hypotheses of `gadd_k_passes` (section 15: $p \ge 4$, $2k + 1 \le 2^p$) and none on underflow:

- `gadd_excess`: $0 \le E \le 2^{k+2}u^k|v| + D_k u^{k+1}(|x| + |y|)$, with
  $D_k = 2^{k+2}(3\beta_k + 8)$ and $\beta_k$ = `sum_lev k`, an explicit recursion on k
  ($\beta_3 = 44$, $\beta_4 = 342$: $D_3 = 4480$, $D_4 = 66176$, `sum_D_3`, `sum_D_4`);
- `gadd_excess_mixed`: $E \le D_k(u^k|v| + u^{k+1}(|x| + |y|))$, claim 2 with $B = 0$;
- `gadd_excess_operands`: $E \le D_k(1 + u)u^k(|x| + |y|)$, claim 1;
- `gadd_excess_result`: $E \le 2D_k u^k|v|$ when $|v| \ge u(|x| + |y|)$, claim 3;
- `gadd_width`: for an interval sum whose two lanes are guarded sums of the same length (the upper
  bound, and the negated lower bound), the width exceeds the exact one by at most the two lanes'
  mixed bounds added;
- `add_k_excess_rho`: the network before the guard (the guard returns its value), relative to
  $\rho = 2u$ and to the heads: $E \le 3\rho^k|v| + (3\beta_k + 8)\rho^{k+1}(|x_0| + |y_0|)$.

**The constants are not sharp**: $D_3 = 4480$ and $D_4 = 66176$ against the measured 3.87 and 6.53
(14.4); the proof bounds every rounding by $\rho$ times its result, and the errors carried down to
the bottom level by their count. **No $\eta$ term**: every rounding of the network rounds a sum of
numbers of the format, a multiple of $\eta$, and its error, a multiple of $\eta$ less than one ulp
of the result, is at most $\rho$ times the result; it is 0 when the result is subnormal
(`err_rel`, `RU_rel`).

**At k = 2** nothing new: `gadd` is `add_k` (`UpwardKRealInstances.gadd_2`); with $m = 0$ it is the
shipped `add_r`, proved within $64u^2|v| + 16\eta$ for $p \ge 6$; the design's $m = 1$ is another
network (`docs/developer/design/upward-k.md`, "The sum"), for which no bound is proved (measured within
$3.94u^2|v|$, 14.4).

**The proof** (*machine-checked*; the file's header gives the details). The excess is the sum of
three roundings, $E = H + d_b + d_{rn}$; every other operation of the network is exact.

1. *The heads* (`heads_exact`): $s_0 = \mathrm{RU}(x_0 + y_0)$ with $\varepsilon_0 = s_0 - (x_0 +
   y_0) \le \rho|s_0|$; the cascade's differences are exact, its limbs below $\varepsilon_0$
   decrease by $\rho$, and its last error is $H \le \rho^{k-1}\varepsilon_0$.
2. *The levels* (`gather_main`): the operands' limbs and the pairs `two_sum_nonpos`$(x_i, y_i)$
   decrease by $\rho$ (`canon_geo`, `zipw_geo`); every level above the bottom is exact; the bottom
   level's sum rounds $2k - 3$ times, $d_b \le \beta_k\rho^k(\varepsilon_0 + \rho(|x_0| + |y_0|))$.
3. *The top* `two_sum`$(s_0, t_1)$ is exact (section 15's `head_mult`), and the renormalization
   of the aligned levels is exact but for its last sum (`renorm_top_excess`, `renorm_excess`):
   $d_{rn} \le \rho^{k-1}|g + t_2 + \cdots + t_k|$.
4. *The arithmetic* (`excess_algebra`, `head_le_value`): with $\rho \le 1/8$ ($p \ge 4$),
   $|s_0| \le \frac87(|v| + \rho(|x_0| + |y_0|))$, the levels below $t_1$ sum to at most
   $\rho^2(2|s_0| + 3(|x_0| + |y_0|))$ and $|x_0| \le \frac87|x|$.

**Measured before the proof** (`py/w2/check_excess.py`, exact integer arithmetic on
`py/w1/sim.py`, the operand classes of `py/p1/check_levels.py` plus opposite heads with the largest
tails; small differences reach the subnormal range): each intermediate claim the proof states
(the exact differences, the contractions, the levels' bounds, $E = H + d_b + d_{rn}$ against the
network, the final bounds), 20 000 cases per precision and k; files `results/w2/excess_p*.txt`.
No claim failed, including where the hypotheses fail ($p = 2$, 3; $k = 8$ at $p = 4$). The
largest $E/(u^k|v| + u^{k+1}(|x| + |y|))$ met:

| $p$ | k = 3 | k = 4 | k = 5 | k = 6 | hypotheses |
|---|---|---|---|---|---|
| 2 | 2.76 | 2.82 | 2.80 | 3.43 | fail ($p < 4$, $2k + 1 > 4$) |
| 3 | 3.40 | 2.85 | 6.26 | 3.18 | fail ($p < 4$) |
| 4 | 2.94 | 3.19 | 4.91 | 3.82 | hold (k = 7: 4.59; k = 8, where they fail: 4.56) |
| 5 | 3.59 | 3.40 | 5.04 | 5.15 | hold |
| 8 | 2.75 | 2.73 | 6.49 | 3.23 | hold |
| 11 | 3.11 | 2.99 | 2.89 | 4.76 | hold |
| 24 | 3.05 | 3.85 | 8.65 | 5.86 | hold |

At k = 5 the samples go above the 3.71 of 14.4 (8.65 at $p = 24$): random searches, lower bounds of
the constant, far below the proved $D_5$.

**$B = 0$ measured on the C++ model** (`cpp/wide.cpp` compiled with `-DUPK_BLOW=0`: its measures over
ALL cases, near underflow included, with no $\eta$ term; narrow formats, tails down to $\eta$ as in
14.4's `n_*` runs; 48 threads of the machine of 14.4; files `results/w2/n_*_B0.txt`). No violation;
the largest $E/(u^k|v| + u^{k+1}(|x| + |y|))$ over all cases, and no case with $v = 0$ and $E > 0$:

| k | format | enumeration | cases | all cases, $B = 0$ | far from underflow |
|---|---|---|---|---|---|
| 3 | $p = 4$, $e_{\min} = -18$ | all tails | $7.2\cdot10^{9}$ | 3.44 | 3.44 |
| 3 | $p = 5$, $e_{\min} = -20$ | D = 3, s = 2 | $1.6\cdot10^{10}$ | 3.55 | 3.55 |
| 4 | $p = 4$, $e_{\min} = -18$ | D = 4, s = 16 | $8.2\cdot10^{9}$ | 5.55 | 0 (3% far, all exact) |
| 3 | $p = 3$, $e_{\min} = -14$ | all tails | $6.4\cdot10^{7}$ | 2.98 | 2.98 |
| 4 | $p = 3$, $e_{\min} = -16$ | all tails | $4.9\cdot10^{9}$ | 6.07 | 6.07 |

The last two rows are outside the proof's hypotheses ($p < 4$). Relative to the result alone the
same runs give no constant (28672 at k = 3, $p = 4$), as 14.1 found.

## 17. Step W3: the product's width bound proved at three and four limbs, under a condition on the limbs

Added in step W3 of the work breakdown. Claim 5 of 14.4, the guarded product's excess relative to
the exact value, is *machine-checked* in the library at k = 3 and k = 4, with **no $\eta$ term**,
for values above an explicit threshold and, added after the step, at every size under a condition
on the operands' limbs: `proofs/theories/UpwardKRealMulExcess.v` (the blocks and the
renormalizations of three and four limbs), `UpwardKRealMulExcess3.v` and
`UpwardKRealMulExcess4.v` (the networks and the bounds above a threshold),
`UpwardKRealMulExcessLimbs.v` (the bounds under the condition on the limbs), in the build and the
hand audit (the four allowed axioms). **Not for every k**: the bound is false for the generic
product from k = 6 (below), so the proof is on the generic definitions instantiated at k = 3 and 4
(`mul3_net`, `mul4_net`: `mul_k` unfolded by computation, then the network's operations named one
by one). k = 5 is neither proved nor refuted.

With $u = 2^{-p}$, $\rho = 2u$, $\eta = 2^{e_{\min}}$, $v$ = `lsum P * lsum Q` and $E$ =
`lsum (gmul n P Q)` $- v$, for every guard depth n and under $p \ge 7$:

- `mul3_limbs`, `mul4_limbs` (`UpwardKRealMulExcessLimbs.v`, added after the step: the promise
  stated with a **condition on the limbs** of the operands instead of a threshold on the result):
  in each lane of the interval product's case table (both operands canonical of values $\ge 0$; or
  one operand canonical of value $\le 0$ and the other the negation of such a list, in either
  order: `lane3`, `lane4`), for operands $P = (a_0, a_1, \ldots)$, $Q = (b_0, b_1, \ldots)$ with
  $\eta \le \rho^{k+1}|a_0b_0|$ and ($a_1b_1 \le 0$ or $|a_0b_1| + |a_1b_0| \ge 16\eta$ at k = 3,
  $64\eta$ at k = 4) (`limbs3`, `limbs4`), the result is canonical and $0 \le E \le 768u^3|v|$
  (k = 3), $10752u^4|v|$ (k = 4), **at every size of $|v|$**. `mul3_limbs_width`,
  `mul3_limbs_zero` and the same at four limbs: the interval's width and the case where both
  operands contain zero, in the same form. In the two mirror lanes $a_1b_1 \le 0$ always, and the
  condition is the heads' alone (`limbs3_mirror`, `limbs3_oppl`, `limbs4_mirror`,
  `limbs4_oppl`). In the first lane $a_1b_1 \ge 0$: $a_1b_1 \le 0$ means a second limb 0 in one
  operand (its later limbs are then 0 too), and then only the heads' condition is needed;
  otherwise the products of a head by a second limb must reach $16\eta$ ($64\eta$).
  $P = Q = (0.875, -2^{-1074}, 0)$ falls outside ($a_1b_1 = \eta^2 > 0$, $|a_0b_1| + |a_1b_0| =
  1.75\eta$). The heads' condition reads $|a_0b_0| \ge 2^{e_{\min} + (k+1)(p-1)}$, $2^{-866}$ and
  $2^{-814}$ in binary64. An operand with head 0 (an operand equal to 0) is outside.
- `mul3_lane`, `mul4_lane` (the first form, kept): the same with a threshold on the result instead:
  the result is canonical and
  $0 \le E \le 768u^3|v|$ when $|v| \ge \max(64, 2^{e_{\min} + 4p})$ (k = 3),
  $0 \le E \le 10752u^4|v|$ when $|v| \ge \max(1024, 2^{e_{\min} + 5p})$ (k = 4).
  In the two mirror lanes the threshold is $2^{e_{\min} + 4p}$, resp. $2^{e_{\min} + 5p}$, alone
  (`mul3_width_mirror`, `mul3_width_oppl` and the same at four limbs); 64 and 1024 are needed in the
  first lane only (`mul3_width_first`, `mul4_width_first`), and the proof uses them only where both
  operands have a nonzero second limb. In binary64, $2^{e_{\min} + 4p} = 2^{-862}$ and
  $2^{e_{\min} + 5p} = 2^{-809}$.
- `mul3_width`, `mul4_width`: an interval whose upper bound and negated lower bound are each a lane
  is wider than the exact one by at most $A_ku^k$ times the sum of the two exact bounds'
  magnitudes; `mul3_width_zero`, `mul4_width_zero`: both operands contain zero, the bound is the
  greater of two lanes' results (`lexmax_sel`), and exceeds the greater exact value by at most
  $A_ku^k$ times the greater magnitude when both candidates are above the threshold.
- `mul3_core`, `mul4_core`: the network itself, on numbers whose products by a head are $\le 0$,
  whose limbs decrease by $\rho$, with either all products of two tails $\le 0$ (regime I) or
  $|a_0b_1| + |a_1b_0| \ge 16\eta$ (k = 3), $64\eta$ (k = 4) (regime II), and
  $\eta \le \rho^{k+1}|a_0b_0|$: its result is **canonical**, so the guard returns it unchanged
  (the network needs no pass), and $0 \le E \le 88\rho^3|a_0b_0|$ (k = 3), $640\rho^4|a_0b_0|$
  (k = 4).

**The threshold is real.** Below it the bound fails: in binary64, $P = Q = (0.875, -2^{-1074}, 0)$,
$|v| = 0.766$, has $E \approx 1.3u^2|v|$ (about $2^{-106}$), $E/(u^3|v|) \approx 1.2\cdot10^{16}$
(the same at k = 4 with a fourth limb 0, $E/(u^4|v|) \approx 1.1\cdot10^{32}$; a two-limb
accuracy). The products of a head by a tail, $-0.875\eta$, round up to 0, so that
$t_1 = 0$, while the product of the two tails, $\eta^2 > 0$, rounds up to $\eta$: $t_2 = \eta > 0$,
and the renormalization's first sum rounds the head up by one ulp, which the second limb takes back
but for one unit in its own last place. *(Corrected after the step: this section said
$E \approx 2u|v|$, which its own ratios contradict; checked through the generated four-limb listing
of `upward_mul_4` with the generator's interpreter, whose result is
$(0.765625 + 2^{-53}, -(2^{53} - 1)2^{-106}, 0, 0)$.)* `threshold.py tiny` (heads of
three bits from $2^{-3}$ to $2^4$, tails of 1 to 6 $\eta$ at the second limb or a normal second
limb and 1 to 3 $\eta$ at the third, every pair, the three lanes) finds the largest $|v|$ with
$E > 1000u^k|v|$ at 0.766 at k = 3 and 4, in binary64, binary32 and at $p = 11$ ($e_{\min} = -60$),
the same operands each time. In the mirror lanes no case of this search fails (at most
$21.4u^k|v|$): every product of two tails is $\le 0$ there (regime I, which needs no lower bound on
the products by a head), and only the threshold's second term is needed (below). Between 1 and 64
(k = 3), 1024 (k = 4) the threshold theorems do not cover the first lane; the condition on the
limbs does wherever a second limb is 0 or the products of a head by a second limb reach $16\eta$
($64\eta$), at every size: regime II needs those products to exceed the $\eta$'s the roundings of
products add to the lower levels (up to $7.6\eta$ in $t_2$ at k = 3) by a margin, and with tails of
at least $\eta$ the size threshold gets it from $a_0 + b_0 \ge 16$ (resp. 64), which
$a_0b_0 \ge 64$ (1024) gives. The term $2^{e_{\min} + (k+1)p}$ gives $\eta \le
\rho^{k+1}|a_0b_0|$, the heads' condition: the head's product far above the subnormals, so that
the renormalization's hypotheses hold and its $\eta$'s are below $\rho^k|a_0b_0|$.

**The condition on the limbs, measured before the proof** (`py/w3/limbs.py`, files
`results/w3/limbs_*.txt`; heads of three bits from $2^{-3}$ to $2^4$, second limbs 0, $-c\eta$
with c from 1 to 80, or normal, third limbs 0 or a few $\eta$, every pair, plus 20 000 random
pairs with heads down to the subnormals; 377 000 pairs in the three lanes, for $p$ = 5, 7, 8, 11,
24, 53 at k = 3 and 4). Where the condition holds no case fails (canonical, no pass, $0 \le E \le
A_ku^k|v|$): about 345 000 first-lane and 369 000 mirror-lane cases per format at k = 3, 300 000 and
368 000 at k = 4, of which about 31 000 have a second limb 0; the largest $E/(u^k|v|)$ there is 14.8
(first lane) and 37.6 (mirror lanes) at k = 3, 31.7 and 75.7 at k = 4, at sizes from $2^{-17}$ to
$2^{13}$. Where the heads' condition holds but $a_1b_1 > 0$ and the products of a head by a second
limb are below $16\eta$ ($64\eta$), the cases with $E > 1000u^k|v|$ all have $|a_0b_1| + |a_1b_0|
\le 1.875\eta$, in every format where such cases occur ($p \ge 11$ at k = 3, every $p$ at k = 4):
the constants 16 and 64 are about 8 and 34 times what these runs need.
$P = Q = (0.875, -\eta, 0, \ldots)$ is outside the condition, with $E/(u^k|v|) = 1.2\cdot10^{16}$
($1.1\cdot10^{32}$ at k = 4) in binary64. At $p = 5$, outside $p \ge 7$, no case fails either.

**False from k = 6** (`py/w3/generic_k.py`, binary64, $|v| \approx 1$): $P = (1, -2^{-900}, 0,
\ldots)$, $Q = (1, -2^{-60}, -2^{-120}, 0, \ldots)$ give $E/(u^k|v|) = 6.1\cdot10^{-5}$,
$1.2\cdot10^{-4}$, $1.2\cdot10^{-4}$ at k = 3, 4, 5, then $5.5\cdot10^{11}$ at k = 6 and
$5.0\cdot10^{27}$ at k = 7 ($E/|v| = 2^{-279}$ from k = 5 on). From k = 5 the level 2 gathers its
products by `two_sum3` (the levels $j \le k - 3$), and the positive product of two tails
$a_1b_1 \approx 2^{-960}$, far below $a_0b_2 = 2^{-120}$, loses about $\rho^3|a_0b_2|$ there: below
$u^5$, far above $u^6$. No constant $A_k$ exists for this network from k = 6; changing the network
is outside this step.

**The constants are not sharp**: 768 and 10752 against the measured lower bounds 61 and 127 of
14.4; the core's 88 and 640 against at most 4.97 and 4.63 measured (below). The proof bounds
every rounding by $\rho$ times its result, plus $\eta$ where its argument is a product (a rounding
of a sum of numbers of the format has no $\eta$ term, `RU_rel`); the products of the levels
$\ge 2$ by those of the level 1, $X = |a_0b_1| + |a_1b_0|$ (each $|a_ib_j| \le \rho^{i+j-1}X$); then
$\rho^k|a_0b_0|$ becomes $u^k|v|$ with $\rho = 2u$ and $|a_0b_0| \le \frac{32}{31}|v|$, a factor
$2^k\cdot\frac{32}{31}$.

**The proof** (*machine-checked*; the files' headers give the details).

1. *The blocks* (`UpwardKRealMulExcess.v`): a product and its error, `prod_pair`, exceed $ab$ by at
   most $4\eta$; `two_sum`, `two_sum_nonpos`, `two_sum3_any` and the chain of fused operations
   (`ts_spec`, `tsn_spec`, `ts3_spec`, `rchain_err`, `rsum_err`) with their excess and the
   magnitudes of their results; `renorm3` and `renorm4`: the renormalization of
   $[p; t_1; t_2]$ and $[p; t_1; t_2; t_3]$ is canonical and exceeds its input's sum by at most
   $2\rho^2(|t_1| + |t_2|)$, resp. $2\rho^2(|t_2| + |t_3|) + 3\rho^3|t_1|$, when $t_1 \le 0$,
   $|p| \ge 8(|t_1| + |t_2| (+ |t_3|))$, $|p| \ge 2^{e_{\min} + p + 2}$ and the lower terms are
   $\le 0$ or small against $t_1$ (at four limbs also $\mathrm{ulp}(\mathrm{RU}(t_2 + t_3)) \le
   \mathrm{ulp}(t_1)$).
2. *The levels* (`mul3_core`, `mul4_core`): $|t_1| \ge \frac{63}{64}(\frac{63}{64}(\frac{63}{64}X -
   2\eta) + |e_{00}|)$; at k = 3, $|t_2| \le \frac{23}{20}(\frac{21}{4}\rho X + \rho|e_{00}| +
   \frac{33}{5}\eta)$; at k = 4, $|t_2| \le \frac{21}{4}\rho X + \frac{26}{25}\rho|e_{00}| +
   \frac{27}{25}\eta$ and $|t_3| \le \frac{33}{25}(\frac{201}{10}\rho^2X + \frac{51}{25}\rho^2|e_{00}|
   + \frac{58}{5}\eta)$. In regime I every term of the lower levels is $\le 0$, and at k = 4
   $|t_2| + |t_3| \le 6\rho X + 2\rho|e_{00}|$ with no $\eta$; in regime II the lower levels are
   at most half of $|t_1|$. `mul4_core` keeps its hypotheses with a disjunction or an implication
   out of the context of `lra`, which case-splits on each of them: the file compiled in about
   800 s with them in the context (1058 s in the parallel build), in about 10 s without
   (*measured*, after the step).
3. *The lanes*: a canonical operand is within $\rho$ of its head, its tails $\le 0$
   (`canon3`, `canon4`), so that in each lane the products by a head are $\le 0$, and in the mirror
   lanes every product of two tails too; in the first lane a zero second limb makes every tail 0
   (regime I), and otherwise $X \ge (a_0 + b_0)\eta$. Under the condition on the limbs
   (`mul3_limbs`, `mul4_limbs`) the regime is read on the second limbs ($a_1b_1 \le 0$ gives
   regime I, $X \ge 16\eta$, resp. $64\eta$, regime II), $\eta \le \rho^{k+1}|a_0b_0|$ is assumed
   instead of derived from the threshold, and $|a_0b_0| \le \frac{32}{31}|v|$ comes from the lane
   (`vbounds`), with no lower bound on $|v|$.

**Measured before the proof** (`py/w3/claims.py`, exact rational arithmetic on the network of
`py/w3/net.py`, which is `mulfix.mul_kv` with flags 9 operation for operation, cross-checked on 7200
cases; operands with tails of every size down to $\eta$, heads from near the subnormals to $2^{40}$,
the three lanes; 20 000 pairs per row, 60 000 cases): every intermediate bound the proof states, the
core's and the lanes' bounds. No claim failed where the hypotheses hold ($p \ge 7$); at $p = 5$
($\rho = 1/16$, outside them) the lower bound of $|t_1|$ and $8(|t_1| + \ldots) \le |p|$ fail, as
expected, while the lanes' bounds still hold. The largest ratios:

| k | $p$, $e_{\min}$ | core: $E/(\rho^k\lvert a_0b_0\rvert)$ | lanes above the threshold: $E/(u^k\lvert v\rvert)$ | binade of the largest $\lvert v\rvert$ with $E > 1000u^k\lvert v\rvert$ |
|---|---|---|---|---|
| 3 | 5, −30 (outside: $p < 7$) | 3.79 | 27.5 | $2^{-23}$ |
| 3 | 7, −40 | 4.15 | 32.3 | $2^{-28}$ |
| 3 | 8, −60 | 4.03 | 29.6 | $2^{-45}$ |
| 3 | 11, −60 | 3.64 | 29.1 | $2^{-3}$ |
| 3 | 24, −149 | 3.94 | 30.6 | $2^{-3}$ |
| 3 | 53, −1074 | 4.97 | 30.6 | $2^{-4}$ |
| 4 | 5, −30 (outside: $p < 7$) | 3.50 | 45.5 | $2^{-3}$ |
| 4 | 7, −40 | 4.01 | 62.6 | $2^{-2}$ |
| 4 | 8, −60 | 4.23 | 66.7 | $2^{-5}$ |
| 4 | 11, −60 | 4.63 | 67.4 | $2^{-3}$ |
| 4 | 24, −149 | 4.14 | 65.1 | $2^{-2}$ |
| 4 | 53, −1074 | 3.87 | 60.7 | $2^{-3}$ |

The last column is from the random operands, not a search; `threshold.py tiny` gives the
threshold's searches above. Per binade of $|v|$ (`threshold.py binades`, heads from $2^{-12}$ to
$2^{12}$, 20 000 pairs, the three lanes; files `results/w3/binades_*.txt`), in binary64 and at
$p = 11$: in the first lane every binade from $2^{-24}$ to $2^{-3}$ has cases with $E \approx
2u^2|v|$ (corrected after the step from $2u|v|$: the files' largest ratios are $2/u$ at k = 3 and
$2/u^2$ at k = 4), none from $2^{-2}$ on, and above 1 the first lane stays within $13.0u^3|v|$ and
$29.9u^4|v|$. The mirror lanes stay within $40.6u^3|v|$ and $84.4u^4|v|$ above the threshold;
below it (k = 4, $p = 11$, $e_{\min} = -60$, threshold $2^{-5}$) they reach $1022u^4|v|$ at
$|v| \approx 2^{-25}$, where one $\eta$ is $2^9u^4|v|$: the term $2^{e_{\min} + (k+1)p}$ is needed in
every lane. The two mirror lanes give the same results: their products are the same numbers,
$a_i \cdot (-y_j) = (-a_i) \cdot y_j$.
