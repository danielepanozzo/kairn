# Round-up expansions of k limbs in Rocq: a probe

This directory holds the probe's Rocq files. They are not part of the library's build and
nothing here is shipped. They answer one question: can the round-up interval sum and the
round-up ball sum be defined and proved **once, for every number of limbs k**, rather than once
per k? They also measure what it costs to link the generic proofs to one fixed listing per k.

Everything is proved in the library's **real model**, the model of `proofs/theories/Format.v`
and `Upward2RealSum.v`:

- numbers of the format F, of precision `prec`, with gradual underflow below `2^emin` and
  **no overflow**;
- `RU`, Flocq's rounding toward +infinity;
- a limb list is a list of real numbers, head first, and its value is the sum of its limbs.

Nothing here is about the IEEE layer: special values, overflow, or the bridge from a binary
listing to the real model. "The per-k link" below says what that bridge would need.

## Building

Copy this directory as `upk/` inside the repository's `proofs/` tree, next to `theories/` and
`gen/`. Then, from `proofs/upk/` and with Rocq 9.0.1 and Flocq 4.2.2 on the PATH (the project's
Rocq container):

    sh build.sh lib      # the five library files the probe imports, about 8 s
    sh build.sh          # the probe's files, each one timed
    sh build.sh audit    # Print Assumptions of the main theorems (UpkAudit.v)

`gen_unrolled.py` regenerates `UpkUnrolled.v` from `../py/upk.py`.

## The definitions (UpkDefs.v)

Each definition transcribes `experiments/upward-k/py/upk.py` operation for operation: the same
order, the same operands, the same `min`/`max` forms. Each is built from the two-limb file's own
blocks (`two_sum`, `fast_two_sum`, `two_sum_nonpos`, `add_up`, `sub_up`). The check is
`UpkInstances.add_k_2_is_add_r`: at k = 2 with m = 0, the generic sum **is** the shipped
two-limb listing `Upward2RealSum.add_r`, by `reflexivity` (0.005 s).

| Rocq | upk.py | what it computes |
|---|---|---|
| `rusum_left`, `rusum_bottom` | same | a sum of a list, rounded up step by step (from the first term, or from the last term up) |
| `heads x0 y0 m` | `heads` | `RU(x0 + y0)`, then `m` numbers whose sum is at least its error (two_sum's error, then the four-limb header's cascade) |
| `gather m cs ps eprev carries` | the level loop of `add_k` | the levels 1..k; the first `m` are gathered by `two_sum_nonpos` and their errors carried down, the others are rounded into one number |
| `vsum`, `renorm top b k` | `renorm` | k limbs from a list of terms, by repeated vector sums; the last pass keeps no error |
| `add_k m x y` | `add_k` | the sum of two k-limb lists |
| `pairs_ok`, `canonical_k` | `canonical` | the invariant: every limb in F, and every adjacent pair upper-normalized, `z_i = RU(z_i + z_{i+1})` |
| `test`, `fallback_two`, `safe_n`, `safe`, `gadd m x y` | `tested`, `fallback_two`, `safe` | the guarded sum: keep the result if the test passes; otherwise renormalize again, up to `n` times (`safe`: k − 2 times, at least once; once is the four-limb design's F-A), keeping the first result that passes; otherwise `two_sum(z0, RU-sum of the rest)` padded with zeros |
| `lexmax` | `lexmax` | the greater of two canonical lists: the first pair of limbs that differ decides |
| `spread`, `spread_cheap`, `ball_add`, `ball_add_cheap` | `spread`, `spread_cheap`, `ball_add_B` | the ball's sum in its two-lane form, with the k-limb spread or the limbwise one |
| `mag`, `ball_add_A` | `mag`, `ball_add_A` | the ball's sum in its one-lane, a-priori form |

The product `mul_k` is not transcribed.

## What is proved

"For every k" means one theorem quantified over the lists, proved by induction, with nothing
done per k. "ALL real inputs" means no hypothesis on the operands: they need not be numbers of
F, nor canonical. They only need the same length.

### The sum (UpkSum.v): for every k, every m, all real inputs

| theorem | statement |
|---|---|
| `add_k_upper` | `sum x + sum y <= sum (add_k m x y)`: the result is an upper bound |
| `add_k_length` | the result has k limbs |
| `add_k_format` | every limb of the result is a number of F |
| `add_k_tail_nonpos` | every limb after the head is `<= 0` |
| `add_k_last` | the last two limbs are an upper-normalized pair (k >= 2), by construction |
| `gadd_correct` | the guarded sum is canonical, an upper bound, and has k limbs (through `safe_n_correct`, which holds for any number of renormalization passes) |

None of these needs a lemma of exactness. Each step's result is at least its exact value (the
"upper-bound chain"). Normalization comes from the two-sums' own lemma
(`Upward2RealSum.two_sum_normalized`), which holds for any first operand. The cascade of the
heads is an upper bound for any reals: `casc_ge` is a four-line induction.

**Not proved: the network alone is canonical for k >= 3.** Only its last pair is
upper-normalized by construction. The guarded sum's test and fallback make every result
canonical, for every k. Without them, canonicity would need the exactness and magnitude lemmas
of the width bound (below).

### The invariant (UpkInvariant.v): for every length

| theorem | statement |
|---|---|
| `canonical_strong` | `canonical_k z` holds exactly when every limb is in F and every limb is the rounded-up sum of itself and all the limbs below it, `z_i = RU(z_i + ... + z_{k-1})` (the strong form) |
| `head_round` | for a canonical list: head `= RU(value)`, so `value <= head` and `value > pred(head)`, and the sum of the limbs after the head is `<= 0` |
| `head_nonpos_iff` | head `<= 0` exactly when value `<= 0` |
| `tail_nonpos`, `truncate` | the first j >= 1 limbs of a canonical list are still canonical, and still an upper bound of anything the whole list bounds |
| `canonical_unique` | two canonical lists of the same length and the same value are equal: one representation per value |
| `lexlt_iff`, `lexmax_value` | for canonical lists of the same length, the lexicographic order of the limbs is the order of the values, and `lexmax` returns the greater value (the interval's max and min need no sum) |

The key step of `canonical_strong` (pairwise implies strong) uses one fact: `pred(a) - a` is a
number of F for every `a` in F. It is `-ulp(pred a)` for `a > 0`, and `-ulp(-a)` for `a <= 0`.
So a limb `b > pred(a) - a` has `pred(b) >= pred(a) - a`, and adding the rest of the tail
cannot reach `pred(a)`.

### The guard's passes and the gathered levels (UpkPasses.v): for every k

Step W1 of the design's work breakdown (`docs/developer/design/upward-k.md`). A pass is
`pass z = renorm two_sum z (length z)`, what `safe_n` repeats. The invariant
`inv (a :: t :: ts)`: every limb is in F, the tail `t :: ts` is canonical with `t <= 0`, and the
head `a` is a multiple of `ulp(t)`.

| theorem | statement |
|---|---|
| `vsum_canon` | the vector sum of a canonical list whose head is `<= 0` changes nothing |
| `carry_chain` | for `w <= 0` in F and a multiple of `ulp(t)`, `t :: ts` canonical, `t <= 0`: `renorm two_sum_nonpos (w :: t :: ts)` is canonical, exact (value `w + t + sum ts`), its head is `RU(w + t)`, and for `w = 0` it is `t :: ts ++ [0]` |
| `pass_step` | one pass on a list with the invariant is **exact** (same value) and either gives a canonical list, or shifts: `a + t` is in F and the result is `(a + t) :: ts ++ [0]`, again with the invariant and with one more trailing zero |
| `passes_suffice` | with the invariant and at most n limbs of the tail before its trailing zeros, `safe_n n` never reaches its two-limb fallback: the result is canonical, is the i-th pass for some `i <= n`, and has the input's value exactly |
| `safe_from_P`, `gadd_from_P` | so the guarded sum takes at most k − 2 passes, never the two-limb fallback, and does not change the network's value, **if** the network's result satisfies `P_hyp`: canonical, or the invariant and a last limb equal to 0 |
| `tsn_exact` | `tsn_from` gathers numbers of F that are `<= 0` exactly (the generic form of `two_sum_nonpos_exact`) |
| `heads_np` | the heads' cascade gives numbers of F that are `<= 0` (operands' heads in F) |
| `levels_exact` | with m >= k − 1, under any cancellation, the levels 1..k−1 of `add_k` are exact: the gathered limbs and the bottom level's terms L sum exactly to the cascade's terms plus the operands' tails; the only rounding of the levels is the bottom one, `rusum_left L` |

The quantum arguments use multiples of powers of two: a number of F of magnitude at least `|t|`
is a multiple of `ulp(t)` (`mult_qe`), rounding up keeps a multiple of `2^e` (`RU_mult`), and
between `X - ulp(t)` and `X`, for `X <= t <= 0` a multiple of `ulp(t)`, there is no number of F
(`RU_window`). The error of the head sum, `d = a + t - RU(a + t)`, is a multiple of `ulp(t)` with
`|d| <= |t|`, so it is in F (`RU_head_err`): the passes are exact.

**Not proved: `P_hyp` on the network's results.** It is measured: `../py/w1/check_P.py` (random
deep cancellations, k = 3 to 6, p = 3 and 8: no violation). It is a property of the network's
levels, not of the renormalization alone: `renorm two_sum_nonpos` of arbitrary nonpositive terms
is not canonical in general (about one random list in five fails), and the network's first
renormalization takes k + 1 terms that are not canonical, so `vsum_canon` does not apply to it.
Its vector sum rounds twice (at k = 3, `V = RU(g + RU(t_2 + t_3))`), so its errors can sum to
nearly `-2 ulp(V)`, outside the one-ulp window the passes' argument uses. A proof needs the
magnitudes of the network's levels (`g` against `t_2 + t_3`, and so on), the "magnitude
invariant" of the work breakdown's W1 row. *Added in step P1*: proved in the library, not here,
for every k >= 3 and every m under two hypotheses on the precision, `4 <= prec` and
`2k + 1 <= 2^prec` (`proofs/theories/UpwardKRealPassesNet.v`, `add_k_P` and `gadd_k_passes`; the
probe's README, section 15).

### The ball (UpkBall.v)

| theorem | scope | statement |
|---|---|---|
| `ball_add_contains` | every k, all real centres | the two-lane sum contains `X + Y` whenever `\|X - sum cx\| <= rx` and `\|Y - sum cy\| <= ry`, for **any** sum `add` that is an upper bound and keeps the length |
| `ball_add_cheap_contains` | same | the same with the limbwise spread |
| `ball_gadd` | every k | with the guarded sum, the centre is also canonical and of k limbs, and the radius is in F |
| `ball_add_A2` | k = 2 | the one-lane, a-priori form (radius from `mag(z)` and a proved excess bound) contains `X + Y`, from the proved two-limb bound `Upward2RealSum.add_r_excess` (`A = 64 u^2`, `B = 16 eta`, `prec >= 6`, operands in F and upper-normalized) |

The two-lane form uses only the upper-bound chains (`add_k_upper`), so it holds for every k
with no excess bound. The a-priori form needs an excess bound of the network, and one is proved
only at k = 2. The step from that bound to the radius is generic
(`a_priori_radius`, any `0 <= A < 1`, `B >= 0`). So a generic excess bound would carry
`ball_add_A2` to every k with no new work on the ball.

### Instances (UpkInstances.v, UpkUnrolled.v)

- `add_k_2_is_add_r`: at k = 2, m = 0, the generic sum is `add_r` (`reflexivity`, 0.005 s).
  With the default m = k - 1 = 1, the generic sum gathers level 1 exactly: a different, more
  accurate network than `add_r`.
- `add_r_from_generic`: the generic theorems re-derive `add_r`'s upper bound, formats and
  normalization, for all real operands.
- `guarded_4`: the guarded sum at k = 4, as an instance of `gadd_correct` (nothing per k).
- `UpkUnrolled.v` (generated by `gen_unrolled.py`): the straight-line listings of k = 2, 3, 4.
  For each, `addK_mM_eq` says the listing equals the generic `add_k`, and `addK_mM_correct`
  carries the generic theorems over to the listing.

## The per-k link: what scales and what does not

`gen_unrolled.py` runs `upk.add_k` itself, with symbolic operands. Each operation emits one
Rocq `let`, so the result is the listing a k-limb kernel would execute. The lemma `addK_mM_eq`
(listing = generic definition) is then proved by `reflexivity`, the kernel's conversion. On the
project's Rocq container on a Linux machine (two AMD EPYC 7452, 64 cores):

| k, m | operations | nodes with every `let` inlined | `reflexivity` | `Qed` |
|---|---|---|---|---|
| 2, 0 | 25 | 778 | 0.001 s | 0.001 s |
| 2, 1 | 30 | 1,858 | 0.002 s | 0.002 s |
| 3, 2 | 73 | 422,609 | 0.36 s | 0.34 s |
| 4, 3 | 127 | 137,181,232 | 49–68 s | 47–64 s |
| 6, 5 | 280 | 1.6 · 10^13 | stopped at 900 s (585 MB), not finished | |
| 8, 7 | 493 | 2.3 · 10^18 | not attempted | |

The time follows the size of the term with every `let` inlined, not the number of operations.
`two_sum` uses its `s` three times, so each level of the network multiplies the inlined size.
The kernel compares the two sides as trees, without the sharing that the `let`s express. At
k = 4 the link already costs about two minutes. At k >= 6 it is out of reach.

**Consequence for the IEEE bridge.** `IeeeUpward2Glue.v` links a two-limb kernel this way:

1. a fixed `uinstr` list;
2. the generated function equal to `urunB` of it (`cbv`, then `reflexivity`);
3. the real run `urunR` computed by `cbv`;
4. matched syntactically against the real-model function, also unfolded.

The generic definition does unfold into the same terms as the bridge's real run. The rounding
is `round radix2 (FLT_exp emin prec) Zceil` on both sides (`Statements.RU` is that term), and
`min`, the selects and the operand orders are the same. At k = 2 this is exactly how
`add_k_2_is_add_r` succeeds. But the recipe's steps 3 and 4 work on the inlined terms: the
`cbv` of the real run, the case splits found by matching the goal, the rewrites, and the
syntactic `reflexivity`. So they meet the same growth: fine at k = 2, about a minute per
comparison at k = 4, impossible at k = 8. Step 2 (the IEEE run) has the same shape and is likely
to grow the same way. It was not measured here.

**The scalable route: `add_k_prog`.** The route is to never compare terms, only programs.

- Write the network once, in a monadic style over an "ops" interface, like `upk.py`'s `o`.
  - With the identity monad on R, it is `add_k`.
  - With a state monad that emits `uinstr` and returns positions, it is
    `add_k_prog : nat -> nat -> list uinstr` (inputs x at positions 0..k-1, y at k..2k-1).
- Statement, once for every k and m: for real inputs `x`, `y` of length k, the real run
  `urunR (add_k_prog k m) (map RXFin (x ++ y))` has, at the output positions,
  `RX (XFin z_i)` with `z = add_k m x y`. The same holds for `urunB` through `bridge_up`, under
  the range hypotheses of every rounded value, which are stated over positions with no
  computation.
- Proof: a simulation argument. One lemma per instruction (the value at the new position is the
  operation on the values at the argument positions: `urun_prefix`, `urun_nth_old`), then one
  induction per combinator (`casc`, `tsn_from`, `gather`, `vsum`, `renorm`, `heads`). It
  follows the structure of `UpkSum.v`.
- Per k, the only check left is `K_prog = add_k_prog k m`, an equality of two lists of
  instructions. `vm_compute` checks it in time linear in the listing (about 500 instructions
  at k = 8).
- The selects (`ge_abs`, the mask tests) are decided by the real values, except at NaN, which
  is the oracle `o` of `ustepR`.
- The listing's specials (the `Omega` and infinity selects of the shipped kernels) must be
  emitted too. The theorem then reads "equals `add_k` when the heads are below `Omega`", as
  `upward_add_2_bridge` does at k = 2.
- Difficulty: medium, an estimated 600–1,000 lines, mostly bookkeeping of positions and of the
  environment's prefix. Nothing in it computes on reals, so nothing grows with k. It was not
  attempted here.

## A generic width bound: what it would need

Nothing here bounds how much the sum overshoots, beyond the k = 2 bound that the library already
proves. A bound `sum z - (sum x + sum y) <= A_k |sum x + sum y| + B_k` for every k would need:

1. **Exactness per level.** Proved for every k (`UpkPasses.levels_exact`): with m >= k − 1 the
   levels 1..k−1 are gathered exactly under any cancellation, and the cascade's terms are `<= 0`
   (`heads_np`). Not proved: how far the cascade's sum is above the heads' error (it is an upper
   bound, `casc_ge`; the four-limb header's magnitude conditions are not proved at any k).
2. **Magnitudes per level.** From the strong form, a canonical input has
   `|z_i| <= ulp(z_{i-1})`, so level j is of size about `u^j |v|`. This must be carried through
   `gather` and through every renormalization pass: an invariant on the term lists, by
   induction on the passes.
3. **The rounded levels.** The levels after m, the last `rusum_left` and the last pair each add
   at most one ulp of a term of size `u^j |v|`, plus a multiple of `eta` for underflow.
4. **Cancellation.** When the heads cancel, the later levels become large compared to the
   result, and the bound must stay relative to `|sum x + sum y|`. At k = 2 this is
   `sum_exact_or_big`: the heads' sum is either exact or large. For k limbs a cancellation can
   run through several levels. The bound then needs either exactness of the leading part of the
   network under cancellation (a Sterbenz-like argument per level), or an absolute term in
   `|x| + |y|`. **The first is not enough, and a bound relative to `|sum x + sum y|` alone is
   false from k = 3 on** (`../py/w1/counterexamples.py`, `cex3.py`, `cex4.py`, binary64
   included): the levels 1..k−1 are exact, but the bottom level is a rounded sum whose error is of
   the order of `u^(k+1) (|x| + |y|)`, so once the operands cancel by a whole level it is no longer
   bounded by a multiple of `u^k |v|`; with operands built for it, it is `(2^p - 1) |v|` at k = 3
   and `(2^(2p) - 1) |v|` at k = 4 (`../py/w1/excess_source.py`, `mechanism.py`: it is the whole
   excess). Gathering
   the bottom level exactly too does not help: the same loss moves into the renormalization's
   last rounded sum, which also rounds before the head's cancellation is resolved
   (`../py/w1/bottom_exact.py`, same excess). See README, section 14, for the claims that hold.

The k = 2 proof (`add_r_excess`) is the model. A generic version is an induction over levels
with a magnitude invariant. It is clearly harder than everything in this directory. This agrees
with the design page's plan (`docs/developer/design/upward-multi.md`): four limbs' soundness
first, their width bound after.

## Audit

`sh build.sh audit` prints the assumptions of the 32 main theorems listed in `UpkAudit.v`: the
theorems of the tables above, and the `_correct` lemmas of the three unrolled listings. Each one rests on exactly these four axioms, all in `proofs/audit/allowed_axioms.txt`:

    ClassicalDedekindReals.sig_not_dec
    ClassicalDedekindReals.sig_forall_dec
    FunctionalExtensionality.functional_extensionality_dep
    Classical_Prop.classic

These are the axioms of the standard library's classical reals. No file has `Admitted`,
`admit`, `Axiom` or `Parameter`.

## Effort record

Compile times are in the project's Rocq container on a Linux machine (two AMD EPYC 7452), over five runs
on a shared machine. The library files the probe imports take about 8 s in all.

| file | lines | compile | content |
|---|---|---|---|
| `UpkDefs.v` | 294 | 1.0–1.6 s | the definitions |
| `UpkSum.v` | 714 | 1.4–2.3 s | the sum: upper bound, length, formats, tail signs, last pair, guarded sum |
| `UpkInvariant.v` | 258 | 1.0–2.0 s | the invariant and its consequences |
| `UpkPasses.v` | 786 | 2.3–2.9 s | the guard's passes (exact, at most k − 2 under `P_hyp`) and the gathered levels' exactness |
| `UpkBall.v` | 227 | 1.1–2.0 s | the ball: two-lane for every k, a-priori at k = 2 |
| `UpkInstances.v` | 57 | 1.2–1.8 s | k = 2 is `add_r`; instances |
| `UpkUnrolled.v` | 353 (generated) | 98–134 s | the listings of k = 2, 3, 4 and their links (k = 4 alone: 96–132 s) |
| `UpkAudit.v` | 32 | — | Print Assumptions |
| `gen_unrolled.py` | 139 | — | the tracer |

What was easy, and what was not:

- **The transcription.** The k = 2 instance held by `reflexivity` at the first try.
- **The generic proofs.** Upper bound, formats, signs and last pair are short inductions, one
  lemma per combinator, with no exactness anywhere. This confirms the design: the soundness of
  the round-up sum does not depend on k.
- **The strong invariant.** This needed the format fact on `pred(a) - a`, which is not in the
  two-limb file.
- **Proof engineering.** Lemmas closed out of a section with an implicit `Prec_gt_0` instance
  must get `emin prec` explicitly in `apply`, or the instance is left as a goal. `set` without
  `in *` leaves the hypotheses unfolded.
- **The per-k link by conversion.** This failed beyond k = 4, as measured above. The scalable
  route (`add_k_prog`) is sketched and not attempted.
