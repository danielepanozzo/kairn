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
   [Constants](#4-constants), [Speed](#8-speed)).
2. **The containment proof is generic and cheap; the width bound is the hard part, for every
   option.** Containment needs no accuracy argument at all under rounding upward: every operation
   rounds up, so every network is an upper bound for all real inputs. The generic sum's upper bound,
   output format and its instances were machine-checked (see [the Rocq sample](#5-the-rocq-sample)).
   The width bound (how far above the exact value the result can be) is where the two-limb proofs
   spent their effort, and no generic proof of it exists in the literature for any rounding mode
   that applies here (*from the literature*).
3. **The invariant needs a test from k = 3 on, and the fallback must renormalize up to k − 2 times.**
   The last pair of limbs is canonical by construction for every k; the others are not (rarely on
   random operands, but most results of deep cancellations). The four-limb design's fallback
   (renormalize once, else round to two limbs) stays sound but loses all but two limbs after deep
   cancellations from k = 5 on; renormalizing up to k − 2 times was always enough (*measured*,
   [The invariant](#3-the-invariant)).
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
| `cpp/timing.cpp` | The timing probe (Apple M3 Max). |
| `rocq/` | The machine-checked sample: definitions over lists for every k, the generic theorems, the instances, the per-k link ([below](#5-the-rocq-sample)). |

Nothing outside `experiments/upward-k/` was changed. The two models agree: 3000 random cases (precisions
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
fixes at least the topmost failing pair).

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
relative to the *result* even under deep cancellation. The two-limb listing's choice $m = k - 2$ is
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
loose; sharper ones cost more proof.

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
  not investigated.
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
sh cpp/run_exhaustive.sh 56                           # the exhaustive runs, into cpp/results/ (about an hour on 56 threads)
python3 py/sample.py --n 2000 --procs 48 --ks 2,3,4   # binary64 samples
python3 py/gen_cpp.py > cpp/gen_unrolled.hpp          # the traced C++
clang++ -std=c++20 -O3 -DNDEBUG -ffp-contract=off -frounding-math -I../../include cpp/timing.cpp -o /tmp/timing
# the Rocq sample: copy rocq/ as proofs/upk/ in a checkout, then from proofs/upk/ (Rocq 9.0.1, Flocq 4.2.2):
#   sh build.sh lib && sh build.sh && sh build.sh audit
```
