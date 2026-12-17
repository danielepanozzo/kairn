# Proofs

Every bound that this site calls *proved* is a theorem checked by the proof assistant
[Rocq](https://rocq-prover.org), with [Flocq](https://flocq.gitlabpages.inria.fr/), its library of
floating-point arithmetic. This page says how to check the proofs yourself, what the check prints,
which axioms the proofs rest on, and in which model of arithmetic each statement holds. The
[reference](../reference/index.md) gives, for every operation, the statement in plain mathematics
next to the same statement as Rocq reads it, and the name and file of its theorem.

## Check them yourself

You need Rocq 9.0, Flocq 4.2 and Python 3. The CI uses Rocq 9.0.1 and Flocq 4.2.2
([`proofs.yml`](https://github.com/danielepanozzo/kairn/blob/main/.github/workflows/proofs.yml)).
The proofs do not need anything else from the repository, and no C++ compiler.

**With the container image the CI uses.** From the root of a checkout, with Docker:

```sh
docker run --rm -it --user root -e OPAMROOT=/home/rocq/.opam -e OPAMROOTISOK=1 \
    -v "$PWD":/kairn -w /kairn rocq/rocq-prover:9.0 bash
# then, inside the container:
opam install -y coq-flocq.4.2.2       # a minute or two
opam exec -- make -C proofs -j4       # about an hour: see below
```

The image is the Rocq team's; the workflow pins it by digest. It runs as root because the image's
own user cannot write a directory mounted from the host, and `OPAMROOT` points opam at the
installation the image ships. The files the build writes into `proofs/` then belong to root;
`make -C proofs clean`, in the container, removes them.

**With opam.** Install Rocq 9.0 (the opam package `rocq-prover`), then Flocq 4.2
(`opam install coq-flocq.4.2.2`, the version of the CI), and run `make -C proofs -j4` in a shell
where `rocq` is on the `PATH`.

A full build and audit takes a little over two hours of processor time, and 66 minutes with four
processes on the Linux test machine, a shared machine under load (the CI's runner, with four
processors, took 28.6 minutes at version 0.11.0, before the four-limb sum, and is estimated at
about 33 with it, at most about 52). The 21 certificates of the four-limb sum
([below](#the-four-limb-sum)) are 23 minutes of that processor time, at most 2 GB of memory each;
the largest file of the build needs about 11 GB. `make -C proofs build` builds without the audit,
`make -C proofs audit` builds and audits, `make -C proofs certificates` builds the certificates and
what they need, and `make -C proofs clean` removes what the build wrote.

## What `make -C proofs` does

It builds every file that [`proofs/_CoqProject`](https://github.com/danielepanozzo/kairn/blob/main/proofs/_CoqProject)
lists:

- `proofs/gen/Model.v` and `proofs/gen/Statements.v`, which the generator writes from the kernel
  descriptions: a model of each kernel over the real numbers, and the statement of its claims;
- `proofs/gen/IeeeModel.v` and `proofs/gen/IeeeStatements.v`, generated too: each kernel as a
  function of Flocq's binary floating-point numbers, where operations overflow and operands may
  be infinite or NaN, and its statements there;
- `proofs/gen/IeeeWith.v`, generated too: each kernel that is `constexpr` by the rule of the
  product, in the same model with the operations that constant evaluation computes otherwise as
  arguments (the product, and the guard and the multiplication by infinity of a fix-up where the
  kernel has them), so that the same listing stands for its execution at run time (the fused
  product, the guard that adds $+0$, the multiplication) and in constant evaluation (the plain
  product, the guard that returns its operand, the comparisons of `times_inf_ce`, defined there
  from the C++);
- `proofs/gen/FoldModel.v` and `proofs/gen/FoldStatements.v`, generated too: each fold (a loop
  of kernels along arrays: the sums, the dot products and the largest magnitude) as a function
  on lists, in the two orders in which the library runs it, and its statement in each order;
  each map (a loop that writes an array) as the list of the elements it writes, and each
  convolution (the product of two polynomials) as the list of its coefficients, with one
  statement each;
- `proofs/gen/IeeeFoldModel.v` and `proofs/gen/IeeeFoldStatements.v`, generated too: each fold
  as a function on lists of Flocq's binary floating-point numbers, with its finish, in the same
  two orders; its statement in each order; and, for each kernel that is the step or the
  combination of a fold, the statement that the leading limb of its result is finite only if
  those of its operands are;
- `proofs/theories/`, the proofs written by hand, one theorem `K_correct` per kernel `K` and the
  lemmas they share, the theorems about sums and dot products of arrays, which bound a sum
  made in any order of its additions (`Folds.v`, `Summation.v`, `SummationKernels.v`), the
  quotients and the square root of two limbs over the real numbers, with gradual underflow and
  the term $t_{\mathrm{den}}\,\eta / \lvert d\rvert$ of their bounds (`Div21.v`, `Div22.v`,
  `Sqrt2.v`), and with overflow, infinities and NaN, their full kernels included (`IeeeDiv21.v`,
  `IeeeDiv22.v`, `IeeeSqrt2.v`, `IeeeDivSqrt.v`, on the lemmas about IEEE 754's quotient and square
  root of `IeeeDivSqrtOps.v`; [Division and square root](../developer/design/divsqrt.md)), and the
  first building blocks of Milestone 2: a sum and a product rounded down and up without a
  rounding mode, over the real numbers (`DirectedSum.v`, `DirectedProd.v`) and with overflow,
  infinities and NaN (`IeeeDirected.v`, `IeeeDirectedProd.v`), the neighbors of a number and the
  building blocks that guard their operands (`EntryKernels.v`, `IeeeEntry.v`), the scaling of a
  ball by a power of two over the real numbers (`BallPow2.v`) and, with the special states of a
  ball, with overflow, infinities and NaN (`IeeeBallPow2.v`), the lemma that the product of two
  intervals rests on (`Rectangle.v`), the comparison of the two ways a product is executed
  (`IeeeProduct.v`), with what follows for the 90 kernels whose C++ computes an operation
  otherwise in constant evaluation (the 34 whose only fused operations are products, and 56
  without a product that guard an operand or fix up with `times_inf`), which are `constexpr`: on
  all operands each listing as constant evaluation runs it
  (the plain product, the guard that returns its operand, `times_inf` from comparisons) returns
  outputs of the same values, and the same masks, as the kernel of run time (the fused product,
  the guard that adds $+0$, the multiplication by infinity) (`IeeeTwoExecutions.v`, one theorem
  `K_two_executions` per kernel `K` of `IeeeWith.v`; and for `two_prod` and its entry form
  `two_prod_entry`, which guards its operands at run time (rule R3, the factors of a fused
  operation), `constexpr` through Dekker's product, the same values only when the error term of
  constant evaluation is finite and the product is exact, `two_prod_two_executions_exact` and
  `two_prod_entry_two_executions_exact`), the interval kernels with bounds of one
  limb, on all values:
  the constructor, the negation, the sum, the difference and the product (`IeeeInterval1.v`,
  with the definitions their statements use in `IeeeIntervalVocabulary.v`), and the bounds of
  two limbs over the real numbers: a sum, a difference and a product of two 2-limb numbers,
  moved down or up by a bound of their own error, with how far that moves them
  (`Directed2.v`), and, with overflow, infinities and NaN, the sum of two intervals whose
  bounds have two limbs (`IeeeInterval2.v`) and the conversions of a ball: its bounds as
  numbers of the limb type, the ball of one limb that contains a ball of two, and the ball
  made from an interval of two numbers (`IeeeBallConvert.v`), and the exact interval kernels:
  the negation and the constructor of an interval whose bounds have two limbs, and the hull
  and the intersection of two intervals with bounds of one and of two limbs
  (`IeeeIntervalExact.v`), the difference of two intervals whose bounds have two limbs
  (`IeeeIntervalSub2.v`), the conversions between an interval and a ball of one limb, with
  the midpoint and the radius of an interval and its split at the midpoint
  (`IeeeIntervalConvert.v`), and the product of two intervals whose bounds have two limbs,
  with the product of two bounds on all values (`IeeeIntervalMul2.v`), and the predicates, the
  three-valued comparisons and the relations of IEEE 1788 of intervals with bounds of one and
  of two limbs, all exact (`IeeeIntervalPredicates.v`), and the predicates and the three-valued
  comparisons of balls with a center of one limb, on exact pairs (`IeeeBallPredicates.v`), and
  the ball of one limb made from an interval of two numbers and the split of a ball of one
  limb (`IeeeBallSets.v`), the signs and the split of a ball with a center of two limbs
  (`IeeeBallPredicates2.v`), and the interval of a ball of two limbs, the sum of [c, c] and
  [-r, r] (`IeeeBallConvert2.v`), and the comparisons of balls of two limbs, certain, by the
  distance of the centers that add_ball_2_2 bounds (`IeeeBallCompare2.v`), and the sum of two
  2-limb numbers at the top of the range: it does not overflow when the leading limbs of both
  operands are at most half the largest finite number, a threshold that cannot be raised
  (`IeeeAdd22Top.v`), and the midpoint and a radius of an interval with bounds of two limbs,
  with the ball made of them and the split of the interval at its midpoint
  (`IeeeIntervalConvert2.v`), and whether a ball of two limbs contains a point of two limbs
  (`IeeeBallContains2.v`), and the hull and the intersection of two balls with a center of one
  limb and of two (`IeeeBallHull.v`), and the roundings to an integer, the minimum and the
  maximum of numbers of one limb and of two, exact (`IeeeExactOne.v`, `IeeeExactTwo.v`), and the
  quotient and the square root of an interval of one limb, over the domain of the function, each
  bound the exact one rounded outward or one number beyond it (`IeeeIntervalDiv1.v`,
  `IeeeIntervalSqrt1.v`; [Division and square root of an
  interval](../developer/design/enclosure-divsqrt.md#the-theorems)); and the
  theorems of the folds, `F_seq_correct` and `F_lanes_correct` per fold `F` (`FoldSums.v`), of their steps,
  finishes and bound kernels
  (`StepKernels.v`, `IeeeFoldFinish.v`, `BoundKernels.v`), of the two together
  (`FoldGuarantee.v`), and of the folds and their steps in the model with overflow
  (`FoldTransfer.v`, `IeeeSteps.v`, `IeeeFolds.v`; [below](#sums-and-dot-products-of-arrays));
  the theorems of the maps, `F_correct` per map `F`, and of their steps (`FoldMaps.v`,
  `MapSteps.v`), and of the maps and their steps in the model with overflow
  (`IeeeFoldMaps.v`, `IeeeMapSteps.v`; [below](#loops-that-write-an-array)); of the largest
  magnitude of an array and
  its kernels, over the real numbers and with overflow, infinities and NaN (`FoldNorm.v`,
  `IeeeFoldNorm.v`; [below](#the-largest-magnitude-of-an-array)); of the product of two
  polynomials, over the real numbers and with overflow, infinities and NaN (`FoldConv.v`,
  `IeeeFoldConv.v`; [below](#the-product-of-two-polynomials)); of the radius kernels of the
  ball vectors and of the ball vectors themselves, over the real numbers (`BvRadius.v`,
  `BvReal.v`), and with overflow, infinities and NaN (`IeeeBv.v`), and of the negation and
  the constructor of a ball vector and its scaling by a power of two, in both models
  (`BvNegMake.v`, `IeeeBvNegMake.v`, `BvPow2.v`, `IeeeBvPow2.v`), and of the product of two ball
  vectors over the real numbers, and with overflow its finish, V1 to V3 of both products and V4
  of the product of one limb (`BvConv.v`, `IeeeBvConv.v`, `IeeeBvConvFinite.v`;
  [below](#ball-vectors)); and of the
  kernels of
  the accumulator and what a user of it relies on, over the real numbers and with overflow,
  infinities and NaN (`AccKernels.v`, `IeeeAccKernels.v`, `Accumulator.v`,
  `IeeeAccumulator.v`; [below](#the-accumulator));
- `proofs/gen/UpwardModel.v` and `proofs/gen/UpwardStatements.v`, generated too: the kernels of the
  round-up interval (`kairn/upward.hpp`) as functions of Flocq's binary floating-point numbers, with
  their sums and products rounded upward, and one statement `K_spec` per kernel; and the files
  written by hand that they and the theorems rest on, `proofs/theories/IeeeUpwardOperations.v` (what
  the operations of the family mean: the sum and the product rounded upward, the test for a NaN, and
  the property `max_nl_ok` of a maximum), `IeeeUpwardVocabulary.v` (a state of the round-up
  interval and its members), and the proofs of the 42 theorems and their lemmas
  (`IeeeUpwardMax.v`, the two machine forms of the maximum; `IeeeUpwardOps.v`, `IeeeUpwardRange.v`,
  `IeeeUpwardProduct.v`, `IeeeUpwardArith.v`, `IeeeUpwardExact.v`, `IeeeUpwardPredicates.v`; and of
  the exact operations of stage S1, `IeeeUpwardInteger.v`, the roundings to an integer,
  `IeeeUpwardExtremes.v`, those built on the extremes of the members, `IeeeUpwardOrder.v`, the
  tests of their order);
- the round-up interval of two limbs, `kairn::upward::Interval<T, 2>` of `kairn/upward2.hpp`, `T`
  `float` or `double` (the plan and its decisions:
  [Two and four limbs rounded upward](../developer/design/upward-multi.md)), and its proofs.
  `proofs/gen/Upward2Model.v` and `proofs/gen/Upward2Statements.v`, generated: its 27 kernels
  as functions of Flocq's binary floating-point numbers and one statement `K_spec` per kernel, in
  the vocabulary of `proofs/theories/IeeeUpwardVocabulary2.v`, written by hand (a state of two
  upper pairs and its members). **All 27 kernels have the theorem of their statement**, in
  Flocq's model on all values, which `proofs/gen/Upward2Audit.v` checks: the sum,
  the difference, the negation, the sum with a number, the width and the radius
  (`IeeeUpward2Sum.v`, on the lemmas of `IeeeUpward2SumMag.v`, `IeeeUpward2SumLane.v` and
  `IeeeUpward2SumFacts.v`), the constructor, the conversions from and to the round-up interval of
  one limb and from and to the default interval of two limbs, and the bounds `lower()` and
  `upper()` (`IeeeUpward2Exact.v`), and the predicates `upward_empty_2`, `upward_positive_2`,
  `upward_negative_2` and `upward_zero_2` (`IeeeUpward2Predicates.v`), on the facts about the
  states, their bounds and upper pairs in `IeeeUpward2Facts.v`; and the five products:
  their slow path `upward_mul_special_2`, the one-limb product on the heads, each bound padded
  with a second limb $+0$ (`IeeeUpward2MulSpecial.v`), the product `upward_mul_2`
  (`IeeeUpward2Mul.v`, one lane of it in `IeeeUpward2MulLane.v`), the product by a number
  `upward_mul_num_2` (`IeeeUpward2MulNum.v`, on `IeeeUpward2MulNumSpecial.v` and
  `IeeeUpward2MulNumLane.v`), the square `upward_sqr_2` (`IeeeUpward2Sqr.v`) and the product of
  the functions on arrays `upward_mul_sel2_2` (`IeeeUpward2MulSel2.v`), whose listing was repaired
  before it could be proved ([below](#what-is-proved-and-in-which-model)).
  The conversion to the default interval rounds to nearest and is exact: each bound $(h, l)$
  becomes $(\mathrm{RN}(h + l), h + l - \mathrm{RN}(h + l))$, two exact operations. The conversion
  from it is not exact, since each second limb is the rest $v - \mathrm{RU}(v)$ of a bound $v$
  rounded upward: its claim, proved, is each bound of the result within $4u^2\lvert v\rvert$ of
  $v$ when both bounds are at most $2^{e_{\max}-1}$ in magnitude, and `upward_from_interval_2_pairs`
  states what it computes: for each bound whose rounding upward is below $\Omega$ in magnitude,
  the pair $(\mathrm{RU}(v), \mathrm{RU}(v - \mathrm{RU}(v)))$, the least upper pair at or above
  $v$.
  Over the real numbers, in the model of the files above with every
  operation rounded upward and no overflow: `Upward2RealSum.v` (the sum of two pairs, an upper
  bound of the exact sum $v$ and upper-normalized for all operands, and for upper-normalized
  operands within $64u^2\lvert v\rvert + 16\eta$ of it; and the exactness of the first step of
  Fast2Sum under any rounding), `Upward2RealDefs.v` (the operations of the product, its
  registers of two lanes and its case table), `Upward2RealOrder.v` (the order of
  upper-normalized pairs), `Upward2RealPairMul.v` (the product of two pairs),
  `Upward2RealMulBranch.v` (the fast path of the product of two intervals, every case of signs),
  `Upward2RealExcess.v` (the product's excess, at most $40u^2\lvert v\rvert + 8\eta$), and the
  interval kernels on the two lanes of their registers,
  each canonical, containing the exact range and within its width bound: the sum, the
  difference, the negation, the sum with a number, the width and the radius
  (`Upward2RealSumKernels.v`), the product in the form of its listing, the product by a number
  and the square (`Upward2RealMulKernels.v`). In Flocq's model, the operations the two-limb
  kernels add: their meaning in `IeeeUpwardOperations.v` (the difference and the fused
  multiply-add and multiply-subtract rounded upward, the largest finite number $\Omega$, and
  the properties `min_nl_ok`, `sign_ok` and `same_ok` of a minimum and of the tests of the sign
  and of equality, with the machine forms of each), what they return on all values and the
  upward chain, an operation rounded upward on finite operands being at least its exact
  result (`IeeeUpwardOps2.v`), that the comparisons and arm64's tests of the bits have the
  properties (`IeeeUpwardBits.v`), and the two machine forms of the minimum (`IeeeUpwardMax.v`).
  Between the two models, `IeeeBridgeUp.v`: a straight-line program of these operations with
  finite inputs has, in Flocq's model, the values and the answers of the real model wherever
  no value of the real run reaches $2^{e_{\max}}$. And `IeeeUpward2Glue.v`, the example the
  proofs of the kernels repeat: the generated model of `upward_add_2` is a run of a program of
  the bridge, and for finite inputs where no value of its real run reaches $2^{e_{\max}}$ its
  outputs are finite and have the values of the real model's sum of two intervals
  (`Upward2RealSumKernels.add_2`; a second limb is zero where its head is not below $\Omega$),
  on which the sum's theorem in `IeeeUpward2Sum.v` rests;
- the round-up interval of four limbs, `kairn::upward::Interval<T, 4>` of `kairn/upward4.hpp`, `T`
  `float` or `double` (the plan and its decisions:
  [Four limbs rounded upward, proved for every number of limbs](../developer/design/upward-k.md)),
  and its proofs. `proofs/gen/Upward4Model.v` and `proofs/gen/Upward4Statements.v`, generated: its 27
  kernels as functions of Flocq's binary floating-point numbers, each statement of a listing a named
  value (`Ulet.v`, which `UletWalk.v` walks one statement at a time), and one statement `K_spec` per
  kernel, in the vocabulary over lists of limbs of `proofs/theories/IeeeUpwardVocabularyK.v`, written
  by hand. **All 27 kernels have the theorem of their statement**, in Flocq's model on all values,
  which `proofs/gen/Upward4Audit.v` checks: the sum, the difference, the sum with a number, the width
  and the radius (`IeeeUpward4Sum.v`, on `IeeeUpward4SumSteps.v`, `IeeeUpward4SumLane.v` and
  `IeeeUpward4SumWalk.v`); the negation, the constructor, the conversions from and to the round-up
  intervals of one and two limbs and the bounds (`IeeeUpward4Exact.v`); the predicates
  (`IeeeUpward4Predicates.v`); the conversion from the default interval of two limbs
  (`IeeeUpward4FromInterval.v`); and the four products: their slow path `upward_mul_special_4`, the
  one-limb product on the heads, each bound padded with three limbs $+0$ (`IeeeUpward4MulSpecial.v`,
  on `IeeeUpward4MulFacts.v`), the product `upward_mul_4` (`IeeeUpward4Mul.v`, on
  `IeeeUpward4MulSteps.v`, `IeeeUpward4MulLane.v` and `IeeeUpward4MulWalk.v`), the product by a number
  `upward_mul_num_4` (`IeeeUpward4MulNum.v`, on `IeeeUpward4MulNumLane.v` and
  `IeeeUpward4MulNumWalk.v`) and the square `upward_sqr_4` (`IeeeUpward4Sqr.v`, on
  `IeeeUpward4SqrWalk.v`); all on the facts about states of any number of limbs of
  `IeeeUpwardKFacts.v`. Over the real numbers, for every number of limbs $k$, in the model of the
  two-limb files (every operation rounded upward, no overflow): `UpwardKReal.v` (the networks: the
  building blocks, the sum, the product, the test of the invariant, the fallback and the guarded
  forms), `UpwardKRealSum.v` and `UpwardKRealMul.v` (the sum and the product upper bounds of the
  exact ones, for all real inputs), `UpwardKRealInvariant.v` (canonical lists of limbs and their
  order), `UpwardKRealGuard.v` (the guarded sum and product canonical, for every $k$),
  `UpwardKRealInstances.v` (at two limbs the generic networks are the two-limb real model),
  `UpwardKRealUnfold.v` (one step of each definition on named values), `UpwardKRealPasses.v` and
  `UpwardKRealPassesNet.v` (for $k \ge 3$, from precision 4 and with $2k + 1 \le 2^p$, the guarded
  sum needs at most $k - 2$ renormalization passes and never its fallback),
  `UpwardKRealSumExcess.v` (the width bound of the sum, [below](#what-is-proved-and-in-which-model)),
  and, at three and four limbs only, `UpwardKRealMulExcess.v` (the blocks and renormalizations of the
  product), `UpwardKRealMulExcess3.v` and `UpwardKRealMulExcess4.v` (the product's networks and its
  width bound above a threshold on the result) and `UpwardKRealMulExcessLimbs.v` (the same bound under
  a condition on the operands' limbs, at every size of the result; [below](#what-is-proved-and-in-which-model)).
  And `IeeeUpward4Glue.v` and `IeeeUpward4MulGlue.v`: one lane of the generated sum, written in the
  real model statement by statement, computes the generic guarded sum at $k = 4$ (`add4_lane`), and
  one lane of the generated product the generic guarded product (`mul4_lane`). The kernels' theorems
  are proved by a direct argument on the listings in Flocq's model rather than through these links,
  which are kept as audited theorems (chosen by the steps of the four-limb work; the owner was
  informed on 2026-12-09 and may reverse it);
- the round-up interval of $k$ limbs, for every number of limbs $k$ (the design page's
  [Every number of limbs](../developer/design/upward-k.md#every-number-of-limbs)), and its proofs.
  `proofs/gen/UpwardKModel.v`, generated from one description, `gen/kairn_gen/upward_generic.desc`,
  from which the generator also prints the C++ template of the kernels: the networks and the
  kernels as Rocq functions recursive in the number of limbs, on lists of limbs; and
  `proofs/gen/UpwardKStatements.v`, generated: one statement per kernel, the four-limb statement of
  the same operation over lists of one length $k$. **Seven kernels have the theorem of their
  statement**, which `proofs/gen/UpwardKAudit.v` checks: the sum and the difference
  (`IeeeUpwardKSum.v`, on `IeeeUpwardKSumNet.v`, the sum's network for every $k$ by induction on
  its blocks), the sum with a number (`IeeeUpwardKSumNum.v`), the negation (`IeeeUpwardKExact.v`),
  and the product, the square and the product by a number (`IeeeUpwardKMul.v`, on
  `UpwardKMulSums.v`, finite sums of the product's levels, `IeeeUpwardKMulNet.v`, the network of
  one lane, and `IeeeUpwardKMulLane.v`, the product lane `product_lane_ok` and the precision
  condition);
- `proofs/third_party/mr22/`, five files of the machine-checked proofs of double-word additions by
  Muller and Rideau ([MR22](../developer/design/phase0/references.md#mr22), MIT license), which the
  proofs of the two additions use
  ([`MODIFICATIONS.md`](https://github.com/danielepanozzo/kairn/blob/main/proofs/third_party/mr22/MODIFICATIONS.md)
  says what was taken and changed).

Then it runs the audit, in six steps, each of which stops the build on a failure:

1. **A text scan** of every one of those files: none may contain, outside comments and strings, a
   word that introduces an unproved statement (`Admitted`, `admit`, `Axiom`, `Parameter`, and
   their plural and synonymous forms).
2. **The theorems of the generated statements.** `proofs/gen/Audit.v` has, for every kernel that
   is not UNVERIFIED, a definition `K_audit : K_spec := K_correct`, which compiles only if the
   theorem has exactly the generated statement as its type, followed by
   `Print Assumptions K_correct`; the same two lines for each order of every fold that is
   proved (`F_seq_audit : F_seq_spec := F_seq_correct`, and `F_lanes`), and once for every map
   and convolution, which have one statement (`F_audit : F_spec := F_correct`); then the three
   statements of `conv_terms`, which the convolutions share, whose file they name. A script,
   `proofs/audit/audit.py`, reads what Rocq printed and fails on any axiom outside the allowed
   list, on a missing report, or on any output it does not understand.
3. **The theorems that the generated audits do not list**, the same way, from
   `proofs/audit/HandAudit.v`: the IEEE-model theorems of the kernels of Milestone 1 and of
   the first building blocks of Milestone 2 that also have a real-model statement of their own
   domain (these have generated statements as their types, checked by a definition of the same
   form; their descriptions do not name them yet),
   a few facts whose statements are written by hand because they say more about a kernel than
   its claims can express (among them that the sum of two 2-limb numbers does not overflow up
   to half the range, where its claim says a quarter), the theorems about sums and dot
   products of arrays, which are
   about no single kernel, and the lemmas of the first building blocks of Milestone 2 that are
   not generated statements, among them what is proved of `mul_dir_1`, of the interval
   kernels with bounds of one limb, of the bounds of two limbs, of the sum of two intervals
   of two limbs, of the conversions of a ball, of the exact interval kernels (the hull and
   the intersection of intervals of extended real numbers), of the difference of two
   intervals of two limbs (the sum with the negated operand), of the conversions between an
   interval and a ball (the midpoint of a bounded interval; for bounds of two limbs, the half
   of a 2-limb number, the midpoint, each side of the radius and the point of the split), of
   the product of two
   intervals of two limbs (the finite core of the directed product, and what each product of
   bounds gives) and of the predicates and comparisons of intervals and of balls of one limb
   (each relation on the bounds as extended real numbers, and the exact pairs of two_sum_ord),
   and of the hull and the intersection of balls (the tests of the radii, and that the ball of
   a canonical interval contains its members)
   beside their generated
   statements, those about the two executions of a product and the lemmas of the two
   executions of the kernels `constexpr` by its rule, on the listings of
   `proofs/gen/IeeeWith.v`, the theorems about the folds, the
   largest magnitude and the product of polynomials whose statements are written by hand
   ([below](#sums-and-dot-products-of-arrays)),
   the lemmas of the radius of the accumulator and what a user of it relies on
   ([below](#the-accumulator)), the lemmas of the ball vectors in the model with overflow
   ([below](#ball-vectors)), and the lemmas of the round-up interval beside the theorems of its
   kernels, those of two limbs included: the real-model files, the operations of its listings,
   the bridge between the two models, the example that joins a generated kernel to it, the
   lemmas the theorems of the two-limb kernels rest on, the machine forms' proofs of the two
   properties that the square's and the arrays' product's statements add (above), and of four
   limbs the links of a lane of the sum and of the product to the generic networks, the real
   model's theorems for every number of limbs (the passes and the width bound of the sum), and
   the width bound of the product at three and four limbs; and, for every number of limbs, the
   lemmas the theorems of the seven generic kernels rest on, the product lane `product_lane_ok`
   among them.
4. **A negative control**: `proofs/audit/Bad.v`, a false theorem closed with `Admitted`, must be
   rejected by both checks.
5. **The IEEE-model theorem of every kernel that accepts infinite and NaN operands**, from the
   generated `proofs/gen/IeeeAudit.v`, like step 2; then, in the same file, every other
   IEEE-model theorem that a description names: those of the steps and the combinations of
   the folds and of the steps of the maps (and of the two steps of the extended domain that
   have one, `neg_2`, `bv_center_2` and `bv_center_entry_2`), of the folds and the maps in their two orders, of the
   two statements more of the folds of maxima, of the convolutions and of the products of two
   BallVectors; and last, for each kernel whose C++ dispatches on constant evaluation (64), the theorem
   of its two executions (`IeeeTwoExecutions.v`) against the statement the generator prints
   for it in `proofs/gen/IeeeWith.v`, `K_two_executions_spec`, which no description names.
6. **The theorem of every kernel of the round-up interval**, from the generated
   `proofs/gen/UpwardAudit.v`, like step 2: `K_audit : K_spec := K_correct` and
   `Print Assumptions K_correct`, for each of its kernels that the claims mark proved.

Before these steps, it compiles the generated `proofs/gen/Upward2Audit.v` and
`proofs/gen/Upward4Audit.v`, the same audit for the kernels of the round-up intervals of two and of
four limbs, like step 2: `K_audit : K_spec := K_correct` and `Print Assumptions K_correct` for each
of their 27 kernels, each of whose descriptions names its theorem (`ieee_theorem`). Each statement
is for every format from the kernel's minimum precision on; the audit also applies each theorem to
the two formats the kernels are generated for, `K_binary64` at binary64 (`double`: prec = 53,
emax = 1024) and `K_binary32` at binary32 (`float`: prec = 24, emax = 128), discharging the
conditions on the format (0 < prec < emax, and the minimum precision where the statement has one)
by computation, and prints their assumptions too.

It also compiles, before these steps, the generated `proofs/gen/UpwardKAudit.v`, the same audit for
the seven kernels of the round-up interval of $k$ limbs (`gen/claims_upward_k.json` names their
theorems), each theorem also applied to binary64 and binary32 for every $k$, and the three products'
at both formats at the numbers of limbs of the tests ($k$ = 3, 5, 6 and 8) and at binary32 at
$k = 2049$, the largest its precision condition allows, the conditions on $k$ computed by Rocq; then
a second negative control, `proofs/audit/UpwardKBoundary.v`: the same term at $k = 2050$ must be
refused. And a third, for the certificates of the four-limb sum ([below](#the-four-limb-sum)),
`proofs/audit/BadCertificate.v`: the proved checker must accept two certificates as their files
have them and refuse five wrong ones (no step, another goal's certificate, the last step dropped).
And a fourth, for the primitives that the assumption check allows to the theorems of those
certificates alone ([below](#the-primitives-of-the-four-limb-sum)), `proofs/audit/BadPrimitives.v`:
of three theorems that depend on the same two primitives, the one listed for that file must be
accepted, the one listed that also depends on an axiom not allowed must be rejected, and the one not
listed must be rejected.

What it prints, after the compilation lines, shortened where it says `...` (a run of this version):

```text
== assumptions of the theorem of every two-limb kernel of the round-up interval
== assumptions of the theorem of every four-limb kernel of the round-up interval
== assumptions of the theorem of every kernel of the round-up interval of k limbs
  ok           upward_add_2_correct: 4 axioms
      allowed      ClassicalDedekindReals.sig_forall_dec
      allowed      ClassicalDedekindReals.sig_not_dec
      allowed      Classical_Prop.classic
      allowed      FunctionalExtensionality.functional_extensionality_dep
  ok           upward_add_2_binary64: 4 axioms
  ...
  ok           upward_add_2_binary32: 4 axioms
  ...
  ok           upward_add_num_2_correct: 4 axioms
  ...
== negative control: the products' condition at binary32 holds at k = 2049, not at k = 2050
  k = 2049 accepted, k = 2050 refused, as they must be
== negative control: the checker of the four-limb sum's certificates refuses wrong ones
  two certificates accepted, five wrong ones refused, as they must be
== negative control: the primitives of the certificates are allowed to the listed theorems alone
  the listed theorem accepted, the listed one with an axiom and the unlisted one rejected, as they must be
== text scan of the proof files
  268 files: no Admitted, admit, Axiom or Parameter
== assumptions of every theorem that establishes a generated statement
  ok           acc_add_1_correct: 4 axioms
      allowed      ClassicalDedekindReals.sig_forall_dec
      allowed      ClassicalDedekindReals.sig_not_dec
      allowed      Classical_Prop.classic
      allowed      FunctionalExtensionality.functional_extensionality_dep
  ok           acc_merge_1_correct: 4 axioms
  ...
  ok           add_4_4_correct: 22 axioms (a theorem of the certificates: their primitives allowed)
      allowed      ClassicalDedekindReals.sig_forall_dec
      allowed      ClassicalDedekindReals.sig_not_dec
      allowed      Classical_Prop.classic
      allowed      FunctionalExtensionality.functional_extensionality_dep
      primitive    PrimArray.array
      primitive    PrimArray.get
  ...
      primitive    PrimString.string
  ...
== assumptions of the theorems that the generated audits do not list (audit/HandAudit.v)
  ...
== negative control: a false theorem closed with Admitted must be rejected
  FORBIDDEN    audit/Bad.v:9: Admitted
  rejected by the text scan, as it must be
  REJECTED     wrong: 1 axioms
      NOT ALLOWED  wrong
  rejected by the assumption check, as it must be
== assumptions of the IEEE-model theorem of every kernel of the extended domain
  ...
== assumptions of the theorem of every kernel of the round-up interval
  ...
== audit passed
```

Each theorem gets a line `ok` or `REJECTED`, with the axioms its proof depends on, each marked
`allowed` or `NOT ALLOWED`, or `primitive` for a primitive allowed to a theorem of the four-limb
sum's certificates ([The primitives of the four-limb sum](#the-primitives-of-the-four-limb-sum)),
which `Print Assumptions` counts among the axioms; in the control, the admitted theorem `wrong` shows up as an axiom named
after itself, which is how an unfinished proof is caught. In this version most audited theorems
depend on all four axioms. Some depend on two of them only, among them the summation theorems
that use real numbers and nothing of Flocq; the theorems about lists and trees alone depend on
none, and the audit prints `closed under the global context` for them.

A kernel's status in `gen/claims.json` is `proved` only when this audit passes for its theorem,
and the CI runs it on every push and pull request. It keeps what the audit printed as the
artifact `proof-audit` of each run of the
[Proofs workflow](https://github.com/danielepanozzo/kairn/actions/workflows/proofs.yml):
`make.log`, the whole output of `make -C proofs`, with the axioms of every audited theorem, and
the files `audit/*.out`, what Rocq printed for each audit file. The reference page of a kernel
names its theorems and the allowed axioms, and points to that artifact for the axioms of each
theorem, which only a run of Rocq computes.

## The four axioms

Rocq's real numbers are not constructive: proofs about them rest on axioms of Rocq's standard
library. The audit allows exactly four, the ones Phase 0 found under every theorem about real
numbers it checked ([Verification](../developer/design/phase0/verification.md#axiom-policy-for-ci));
Flocq adds none. A fifth would need the owner's approval
([D1](../developer/design/phase0/decisions.md#d1-proof-assistant)).

| Axiom | In the standard library | What it says |
|---|---|---|
| `ClassicalDedekindReals.sig_forall_dec` | the construction of the real numbers | for a decidable property of the natural numbers, either it holds for every $n$, or an $n$ for which it fails can be found |
| `ClassicalDedekindReals.sig_not_dec` | the construction of the real numbers | for every proposition $P$, one can decide between "not $P$" and "not not $P$" |
| `FunctionalExtensionality.functional_extensionality_dep` | the functional extensionality module | two functions that agree on every argument are equal |
| `Classical_Prop.classic` | classical logic | every proposition is true or false (the excluded middle) |

The list is in
[`proofs/audit/allowed_axioms.txt`](https://github.com/danielepanozzo/kairn/blob/main/proofs/audit/allowed_axioms.txt).

### The primitives of the four-limb sum

One exception, by the owner's decision of 2026-12-16. The proofs of the sum and the difference of
four limbs ([below](#the-four-limb-sum)) run a decoder of their certificates in Rocq's virtual
machine, and the decoder uses Rocq's built-in 63-bit integers, strings and arrays. These are not
axioms of a library: each is a type or an operation declared with `Primitive` and computed by Rocq's
kernel and its virtual machine, which `Print Assumptions` lists beside the axioms. The audit allows
exactly the 18 that these proofs use, by name, and only to the theorems that rest on the
certificates, named one by one for each audit file (`CERTIFICATE_PRIMITIVES` and
`CERTIFICATE_THEOREMS` in
[`proofs/audit/audit.py`](https://github.com/danielepanozzo/kairn/blob/main/proofs/audit/audit.py)).
Every other theorem is held to the four axioms, a theorem that depends on anything outside its list
is rejected, and a name on the list that its audit file does not audit, or whose theorem depends on
none of the primitives, fails the audit, so that the list names exactly the theorems that need it;
the fourth negative control, `proofs/audit/BadPrimitives.v`, checks the first two rules.

| Family | Primitives | What they are |
|---|---|---|
| 63-bit integers, `PrimInt63` | `int`, `add`, `sub`, `mul`, `eqb`, `ltb`, `land`, `lor`, `lxor`, `lsl`, `lsr` | the type of the integers modulo $2^{63}$, and their sum, difference, product, comparisons, and bitwise operations and shifts |
| strings, `PrimString` | `string`, `length`, `get` | the type of strings of bytes, the length of a string, its byte at a position |
| arrays, `PrimArray` | `array`, `make`, `get`, `set` | the type of arrays, a new array of a given length, an element, an array with one element replaced |

The theorems, seven: `add_4_4_correct` and `sub_4_4_correct` (`proofs/gen/Audit.v`);
`add_4_4_ieee_correct` and `sub_4_4_ieee_correct` (`proofs/gen/IeeeAudit.v`); `add_4_4_ieee_finite`,
`sub_4_4_ieee_finite`, and the instances of all six and of the two bridges at binary64 and binary32,
`add_sub_4_4_binary64_binary32` (`proofs/audit/HandAudit.v`). The bridges themselves,
`add_4_4_ieee_bridge` and `sub_4_4_ieee_bridge`, rest on no certificate and are held to the four
axioms. What the primitives add to the trusted base is said [below](#the-four-limb-sum).

## What is proved, and in which model

**The bounds are proved over the real numbers.** The generated model describes each kernel as a
function of real numbers in which every operation returns its exact result rounded to the nearest
number of a binary format, with ties to even and gradual underflow. A statement holds for every
precision from the kernel's minimum on and for every exponent range, with exponents unbounded
above, so that nothing overflows: from numbers of the format that satisfy the requirements, it
concludes that the outputs are numbers of the format and satisfy the claims. This is where every
error bound, normalization, exact comparison, rounding and ball containment of the reference is
proved, for every kernel of `gen/claims.json` whose status is `proved`. For `double` and `float` it
is the guarantee whenever no operation inside the kernel overflows.

**What happens at overflow and with infinities and NaN is proved in Flocq's model of IEEE 754.**
There, values are Flocq's binary floating-point numbers, with signed zeros, infinities and NaN,
and the operations overflow as the hardware does, for formats shaped like `binary32` and
`binary64`. Four kinds of statements are proved there:

- For the arithmetic kernels of two limbs: an overflow anywhere in the kernel never produces a
  finite wrong result (if the leading limb of the result is finite, the result is normalized and
  within its bound), and the result is finite under a stated condition on the operands
  ([Milestone 1 statements](../developer/design/milestone1.md#what-is-proved-about-an-arithmetic-kernel)).
- For the layer that gives overflow and non-finite operands a defined result
  ([IEEE-like results](../developer/design/milestone1.md#ieee-like-results),
  [Ball kernels](../developer/design/milestone1.md#ball-kernels)): the full kernels return
  canonical values, the signed infinity on overflow, and what the operation of the limb type
  returns for non-finite operands; comparisons, conversions and constructors behave as stated on
  infinities and NaN; a Ball operation contains every result in every case, the whole line
  and the empty set included; and it returns a finite ball, not the whole line, under a stated
  condition on its operands
  ([when the result is a finite ball](../developer/design/milestone1.md#when-the-result-is-a-finite-ball)).
- For the interval kernels, whose bounds may be infinite and which are stated in this model only
  ([Interval kernels](../developer/design/milestone2.md#what-is-stated-of-an-interval-kernel)):
  the result is a canonical interval, it is empty exactly when an operand is, and it contains the
  exact result for all members of the operands, unbounded operands included; and how close its
  bounds are to those of the exact range. For bounds of one limb, the constructor, the negation,
  the sum, the difference and the product are proved: the bounds of a sum and of a difference
  are the bounds of the exact range rounded outward, those of a product are within one number
  of `T` of that, and the result is bounded exactly when the exact range is within the largest
  number of `T`. For bounds of two limbs, the sum is proved: each bound of a bounded result is
  within $A\lvert v\rvert + B$ of the bound $v$ of the exact range, with the constants of
  [Bounds of two limbs](../developer/design/milestone2.md#bounds-of-two-limbs), a bound of the
  exact range that is zero is returned as zero, and the result is bounded when the exact range
  is within a quarter of the overflow threshold.
- For the conversions of a ball
  ([Midpoint, radius and the conversions](../developer/design/milestone2.md#midpoint-radius-and-the-conversions)):
  the bounds of a ball as numbers of `T` are on their side of every member, with $+\infty$ and
  $-\infty$ for the empty ball, and they are the bounds rounded outward for a center of one
  limb; a ball of two limbs narrowed to one limb, and a ball of two limbs made from an interval
  of two numbers of `T`, are canonical and contain what they are made from, whatever the
  operands are. For an interval whose bounds have two limbs: the midpoint is a canonical
  number of two limbs for every interval (two NaN for the empty set), and that of a bounded
  interval is finite, in the interval and within $3u^2/(1-4u)\,\lvert m\rvert + 2\eta$ of the
  exact midpoint $m$; its radius is $+\infty$ or a finite number with which the midpoint
  contains the interval, and it is finite when both bounds are within a quarter of the
  overflow threshold; the ball made of the two contains the interval; the split at the
  midpoint gives two canonical intervals with a common finite bound; and the empty set, the
  whole line and the half-lines give the values of IEEE 1788. That the midpoint is finite
  rests on a fact about the sum of two 2-limb numbers, proved here: it does not overflow when
  the leading limbs of both operands are at most half the largest finite number. And whether
  a ball of two limbs contains a point of two limbs: a yes or a no is given only when it is
  right, never both, and exactly when it is right if the ball is the empty set or the whole
  line or the point is not a finite number. And the hull and the intersection of two balls,
  with a center of one limb and of two: the result is a canonical ball that contains every
  member of either ball (of both, for the intersection); the hull is empty exactly when both
  balls are, and the intersection is empty when one of them is; when the first ball is empty
  (for the intersection, the whole line) the result is the second as it is, its very limbs, and
  when the second is and the first is not, the first as it is. Not that the hull is the smallest
  such ball, nor that the intersection is inside either ball or empty for disjoint balls.

These statements and the models of the kernels they are about are generated from the kernel
descriptions, like the C++ (`proofs/gen/IeeeModel.v`, `IeeeStatements.v`). Three files are
written by hand and are part of what must be trusted: `proofs/theories/IeeeOperations.v`, which
says what each operation of a kernel means in Flocq's terms, `IeeeVocabulary.v`, the definitions
the statements use (what a canonical value is, what a ball contains), and
`IeeeIntervalVocabulary.v`, the definitions the statements of the interval kernels use (a
canonical interval, its members, the exact range of an operation and its bounds).
The kernels of the last three
kinds are in the generated headers and are `proved` in the claims; whether an operator of the
library calls them yet is said in
[What holds today](../getting-started/guarantees.md#overflow-and-non-finite-values).

**The kernels of the round-up interval are proved in the same model, with their sums and products
rounded upward.** Their models and statements are in files of their own
(`proofs/gen/UpwardModel.v`, `UpwardStatements.v`), so that none of the files above changes: each
operation that rounds is Flocq's `Bplus` or `Bmult` with `mode_UP`, and a maximum is any function
with the property `max_nl_ok`, which both machine instructions that compute it have (two lemmas of
`IeeeUpwardMax.v`). For the sum, the difference and the product of two states, and the sum and the
product with a number, the statement says that the result is a canonical state, empty exactly when
an operand is, containing every result on members, with each bound the bound of the exact range
rounded outward, exactly, and bounded exactly when the range is within the largest number of `T`;
for the others, that they give the same set or the exact answer of the default kernel of the same
name ([The round-up interval: its kernels](../reference/upward.md)). What they do not cover is that
the compiled code computes the operations rounded upward: that is assumed
([What is not machine-checked](../concepts/correctness.md#what-is-not-machine-checked)).

**The round-up interval of two limbs: its 27 kernels are proved, two of them with one property
more of an operation assumed, and one after a repair of its listing.**
Its kernels have generated models and statements in Flocq's model (`proofs/gen/Upward2Model.v`,
`Upward2Statements.v`), in the shape of the one-limb kernels' with a bound of each result's
bounds in place of "exactly rounded" ([Statements](../developer/design/upward-multi.md#statements)).
Each has its theorem, with exactly the generated statement as its type, in Flocq's
model on all values (finite limbs, zeros of both signs, infinities, NaN, overflow), and the audit
checks each (`proofs/gen/Upward2Audit.v`), and each at binary64 and at binary32, the formats of
`double` and `float`, which meet every minimum precision of the family (6 and 7, below). First the
sum family: the sum, the difference, the negation, the sum with a number, the width and the radius
(`upward_add_2`, `upward_sub_2`, `upward_neg_2`, `upward_add_num_2`, `upward_width_2`,
`upward_radius_2`; `IeeeUpward2Sum.v`).
Each result of the four arithmetic kernels is a state, empty exactly when an operand is, and
contains the exact range; on bounded operands whose exact bounds are at most $2^{e_{\max}-1}$ in
magnitude, it is bounded and each of its bounds is within $64u^2\lvert v\rvert + 16\eta$ of the
bound $v$ of the exact range (the negation is exact); a bounded result has every member of the
range within $\Omega$. The width is NaN for the empty set, $+\infty$ for an unbounded interval, at
least the exact width $W$, and for $W \le 2^{e_{\max}-1}$ finite and at most
$\mathrm{RU}(W + 64u^2 W + 16\eta)$; the radius is half of it rounded up, with the same cases. The
proofs: `IeeeUpward2SumMag.v` (operands within the statement's range give a real run below
$2^{e_{\max}}$, the hypothesis of the bridge), `IeeeUpward2SumLane.v` (one lane of the sum and of
the sum with a number on all values, by the upward chain, and in range by the bridge and the real
model) and `IeeeUpward2SumFacts.v` (the five conclusions of a two-limb arithmetic statement from
what a kernel computes, in the manner of `IeeeUpwardRange.upward_arith_facts`, for the other
kernels' proofs). Then the constructor, the conversions and the bounds (`upward_make_2`,
`upward_from_upward1_2`, `upward_to_upward1_2`, `upward_from_interval_2`, `upward_to_interval_2`,
`upward_bounds_2`; `IeeeUpward2Exact.v`) and the predicates (`upward_empty_2`,
`upward_positive_2`, `upward_negative_2`, `upward_zero_2`; `IeeeUpward2Predicates.v`), proved
directly in Flocq's model on the facts about the states, their bounds and upper pairs of
`IeeeUpward2Facts.v` (what the two conversions with the default interval state is in the list
of files above). Then the five products. Their slow path `upward_mul_special_2` is the
one-limb product on the heads, each bound padded with a second limb $+0$, and its theorem is
the one-limb one: a canonical state, empty exactly when an operand is, containing every product
of members, a bounded result having every product within $\Omega$, and no width bound
([decision 9](../developer/design/upward-multi.md#decisions); `IeeeUpward2MulSpecial.v`). The
product `upward_mul_2` (`IeeeUpward2Mul.v`), the product by a number `upward_mul_num_2`
(`IeeeUpward2MulNum.v`) and the square `upward_sqr_2` (`IeeeUpward2Sqr.v`) have the sum's five
conclusions with $40u^2\lvert v\rvert + 8\eta$ in place of $64u^2\lvert v\rvert + 16\eta$, from
precision 7: each lane of their fast path, once its leading product passes the listing's test,
computes the real model's product of two pairs exactly (`IeeeUpward2MulLane.v`,
`IeeeUpward2MulNumLane.v`), whose theorems over the real numbers give the five conclusions; an
element that fails the test takes the slow path, which keeps I1 to I3 and I5′; and inside the
hypothesis of the width bound no element fails it (the fast-path lemmas). **The square's
statement assumes one property more of the maximum `max_nl`: the maximum of two NaNs is a NaN**
(`max_nl_nan_ok`, [decision 10](../developer/design/upward-multi.md#decisions)). Every machine
form of the maximum has it (`IeeeUpwardMax.v`: MAXPD and FMAXNM), so it narrows the functions the
theorem covers, not the code; without it the statement was false (the square of the empty set
could come out nonempty). **The product of the functions on arrays, `upward_mul_sel2_2`, has the
same five conclusions**, from precision 7 (`IeeeUpward2MulSel2.v`), with two differences from the
product's: **its statement assumes one property more of the test `same`**: `same a a` is true for
every `a` that is not a NaN (`same_refl_ok`,
[decision 11](../developer/design/upward-multi.md#decisions)), which both machine forms have
(`IeeeUpwardBits.v`: the IEEE comparison, the test of equal bits), and without which the
statement was false (with a `same` that answers false when its first operand is a zero, the
greater candidate's zero head could be paired with the other candidate's second limb, an upper
bound below the product); and **its listing was repaired before it could be proved**
([decision 12](../developer/design/upward-multi.md#decisions)). The listing computes, for each
bound, two candidate products of a bound of $x$ by a bound of $y$, chosen by the signs, and keeps
the greater; it used to test only the candidates' leading products against $\Omega$, and near
overflow a candidate whose two heads are negative could pass that test and still round its head
up to $\Omega$ with a nonzero second limb, a pair that is not canonical, which the result then took
as a bound (the statement's first conclusion failed; the result still contained the range;
binary64 operands reach it, [open question 7](../developer/design/upward-multi.md#open-questions)).
The listing now tests the four candidates' heads too, and an element that fails the test takes
the product `upward_mul_2`, whose theorem gives the five conclusions; its claims did not change.
The proof: a candidate that passes both tests computes the real model's product of two pairs
exactly whatever the signs of its heads, the greater of two such candidates is the real model's,
and the signs pick candidates that bound every product of members. In Flocq's model, the
operations the listings add are defined and their facts proved on all values, and
`IeeeBridgeUp.v` carries a run of the real model to Flocq's, in one direction: where no value
of the real run reaches $2^{e_{\max}}$, the values in Flocq's model are finite and equal to
those of the real model (`IeeeUpward2Glue.v` does it for the generated model of `upward_add_2`).

**The round-up interval of four limbs: its 27 kernels are proved, for soundness (stage 1), two of
them from precision 4.** Its kernels have generated models and statements in Flocq's model
(`proofs/gen/Upward4Model.v`, `Upward4Statements.v`), and each has its theorem, with exactly the
generated statement as its type, in Flocq's model on all values (finite limbs, zeros of both signs,
infinities, NaN, overflow), which the audit checks (`proofs/gen/Upward4Audit.v`); no statement
assumes more of an operation than every statement does. The statements of the arithmetic (the sum,
the difference, the sum with a number, the products, the product by a number, the square, the width
and the radius) are the design page's [stage 1](../developer/design/upward-k.md#claims): the result
is a canonical state (I1), empty exactly when an operand is (I2), containing every value of the
operation on members of the operands (I3), and bounded only where the exact range is within
$\Omega$ (I5′); the width and the radius are NaN for the empty set, $+\infty$ for an unbounded
interval, and at least the exact width (half of it). **No statement of the arithmetic bounds how
far a result is from the exact one**: the four-limb kernels state no width bound. The conversions'
statements do: to one and two limbs and the bounds, the narrowest state of fewer limbs around the
operand; the negation, exact; and from the default interval of two limbs, each bound within
$16u^4\lvert v\rvert$ of the bound $v$ when both bounds are at most $2^{e_{\max}-1}$ in magnitude.
**The product `upward_mul_4` and the square `upward_sqr_4` are proved from precision 4**
(`min_precision`, [decision 22](../developer/design/upward-k.md#decisions)), which binary32 and
binary64 meet, and the 19 other kernels at every precision: at precision 1 those two statements are
false (the result of a lane whose leading product passes the test below $\Omega$ can overflow in its
head, so it is not canonical: the [design page](../developer/design/upward-k.md#the-minimum-precision-of-the-products)
gives the smallest cases, which `gen/tests/test_upward4.py` pins); at precisions 2 and 3 they are not
proved, and no violation was found in 16,382,044 cases. The kernels are generated for binary64
(`double`, 53 bits) and binary32 (`float`, 24 bits), both at or above precision 4: the audit
checks every theorem at each format (`upward_mul_4_binary32` and `upward_sqr_4_binary32` among them).

**The width bound of the sum is proved in the real model, for every number of limbs, and not carried
to the IEEE statements.** `UpwardKRealSumExcess.v`, in the real model of the generic networks
(every operation rounded upward, gradual underflow, no overflow), for canonical operands $x$ and $y$
of $k \ge 3$ limbs, the guarded sum with $m \ge k - 1$ levels gathered exactly (the shipped $m = 3$ at
four limbs), from precision 4 and with $2k + 1 \le 2^p$, and with no hypothesis on underflow: the
excess $E$ of the result over the exact sum $v$ is at least 0 and at most $D_k(u^k\lvert v\rvert +
u^{k+1}(\lvert x\rvert + \lvert y\rvert))$, $\lvert x\rvert$ and $\lvert y\rvert$ the magnitudes of
the operands' values, $D_k$ an explicit constant, $D_3 = 4480$ and $D_4 = 66176$
(`gadd_excess_mixed`, the form the owner chose for the sum's claim,
[decision 21](../developer/design/upward-k.md#decisions)); with its corollaries, relative to the
operands alone and, where the operands cancel by less than a whole limb, $\lvert v\rvert \ge
u(\lvert x\rvert + \lvert y\rvert)$, relative to the result alone; and `gadd_width`, the width of an
interval sum whose two lanes are such sums. No term in $\eta$: every rounding of the network is of a
sum of numbers of the format. The constants are not sharp (the probe measured at most 6.53 in place of
$D_4$). The step that would carry the bound to the IEEE statements of the four-limb sums is not done,
so their statements claim no width.

**The width bound of the product is proved in the real model at three and four limbs, under a
condition on the operands' limbs, and not carried to the IEEE statements.**
`UpwardKRealMulExcessLimbs.v`, in the same real model, for every guard depth and from precision 7:
for operands $P = (a_0, a_1, \ldots)$ and $Q = (b_0, b_1, \ldots)$ of one lane of the interval
product (`lane3`, `lane4`: both canonical with values at least zero, or one canonical with value at
most zero and the other the negation of such a list, in either order) that meet the condition on the
limbs (`limbs3`, `limbs4`): $\eta \le \rho^{k+1}\lvert a_0b_0\rvert$, $\rho = 2u$ (in binary64 a
heads' product of at least $2^{-866}$ at three limbs and $2^{-814}$ at four), and $a_1b_1 \le 0$ or
$\lvert a_0b_1\rvert + \lvert a_1b_0\rvert \ge 16\eta$ at three limbs, $64\eta$ at four, the guarded
product is canonical (its network needs no pass) and its excess $E$ over the exact product $v$
satisfies $0 \le E \le 768u^3\lvert v\rvert$ (`mul3_limbs`) and $0 \le E \le 10752u^4\lvert v\rvert$
(`mul4_limbs`), **at every size of $v$**, with no term in $\eta$; `mul3_limbs_width`,
`mul4_limbs_width` (the width of an interval product of two such lanes) and `mul3_limbs_zero`,
`mul4_limbs_zero` (both operands containing zero: the greater of two lanes' results) in the same
form. This is the form the owner chose for the product's claim
([decisions 23 and 24](../developer/design/upward-k.md#decisions)). In the two lanes of operands of
opposite signs $a_1b_1 \le 0$ always (`limbs3_mirror`, `limbs3_oppl`, `limbs4_mirror`,
`limbs4_oppl`), so the heads' condition is all they need. The theorems of the first form, with a
threshold on $\lvert v\rvert$ in place of the condition (`mul3_lane`, `mul4_lane`, in
`UpwardKRealMulExcess3.v` and `UpwardKRealMulExcess4.v`), are kept. **Outside the condition the
bound is false**, at results of ordinary size: in binary64 $P = Q = (0.875, -2^{-1074}, 0)$ has an
excess of about $1.3u^2\lvert v\rvert$, $\lvert v\rvert \approx 0.766$, the accuracy of two limbs
(the same at four limbs with a fourth limb 0, which `gen/tests/test_upward4.py` pins through the
listings). The constants are not sharp (the probe's searches bound them below by 61 and 127).
The theorems are about the shapes of a lane's operands; they are not yet linked to the case table of
the kernels, nor carried to their IEEE statements, so **no kernel's statement claims a width**.
**Not for every number of limbs**: the bound is false for the generic product from six limbs (its
level 2 gathers the products by `two_sum3`, which loses a positive product of two tails far below the
level's largest at about $\rho^3$ times that largest), and five limbs are neither proved nor refuted;
the proof is on the generic definitions instantiated at three and four limbs
(`experiments/upward-k/README.md`, section 17).

**The round-up interval of $k$ limbs: seven kernels proved once for every number of limbs, the
products under a condition on the precision.** Its statements (`proofs/gen/UpwardKStatements.v`)
are the four-limb statements of the same operations over two lists of one length $k$, with the
lengths of the result added: the result is canonical, empty exactly when an operand is, contains
every value of the operation on members of the operands, and is bounded only where the exact range
is within $\Omega$; the negation is exact. Each has its theorem, in Flocq's model on all values,
which the audit checks (`proofs/gen/UpwardKAudit.v`). The sum, the difference, the sum with a number
and the negation are proved for every $k \ge 2$ at every precision. The product, the square and the
product by a number are proved for every $k \ge 3$ with $4(k-1)^2 \le 2^p$: in binary32 up to
$k = 2049$, in binary64 up to $k = 47\,453\,133$. The condition is sufficient, not necessary (at
$k = 4$ it asks for precision 6, the four-limb proof for 4); a minimum precision of at most 24 bits
is acceptable to the owner: "i only plan to use float and double". **Not proved**: that the generic
model at $k = 4$ computes what the shipped four-limb model computes (measured only: the two agree on
every state drawn; the shipped kernels of two and four limbs keep their own theorems); any width
bound for these kernels, the product's in particular; the products at $k = 2$ (the two-limb kernels
have their own); and the product's slow path `mul_special_k` on its own, which is proved only as part
of the product. The design page's
[Every number of limbs](../developer/design/upward-k.md#every-number-of-limbs) gives the details.

## Sums and dot products of arrays

A fold is a loop of kernels along arrays: `sum_1`, `sum_2`, `sum_fast_2` (the fast addition),
their `_entry` forms for arrays that the program fills, `dot_1` and `dot_2`, and the sums of the
magnitudes `sum_abs_1_entry` and `sum_abs_2_entry`, whose values $v_i$ are $\lvert x_i\rvert$. Three
things are proved of each, in the real model.

**The bound of the fold, in both orders.** The generated model of a fold `F` is two functions on
lists: `F_seq`, the elements taken one after the other, and `F_lanes W`, the order of a loop
with `W` partial results that are combined at the end, as a SIMD loop runs it. `F_seq_correct`
and `F_lanes_correct` (`FoldSums.v`) have the generated statements as their types: for every
list of valid elements, and in the lane order for every `W`, the result is valid and within

$$\bigl((1 + \varepsilon)^{n-1} - 1\bigr)\sum_i \lvert v_i\rvert$$

of the exact sum of the $n$ values $v_i$, with $\varepsilon$ the relative error of the addition;
for a dot product there is one more factor for the products, and a term for underflow
([the statements](../developer/design/milestone2.md#sum-dot-axpy-convolution)). The bound does
not depend on the order, which is why one statement serves the scalar loop and the SIMD loop.
The proofs show that the generated step and combination are the ones the theorems of
`SummationKernels.v` are about, and apply those theorems. For a sum of magnitudes, the step
first takes the magnitude of the element, which is exact (`generic_format_abs` for one limb,
`abs_2_correct` of `Sign.v` for two); so the fold on the elements is the sum on their magnitudes,
and the theorems of the sum apply to that list.

**The exported bound.** A program cannot write $(1 + \varepsilon)^{n-1} - 1$ in floating
point. The kernels `bound_sum_1`, `bound_sum_2`, `bound_dot_1` and `bound_dot_2` compute, from a
count $m$, a number $g$ of the format (and for a dot product a second one, $t$) and a flag
`ok`; `K_correct` (`BoundKernels.v`) proves that when `ok` is true, $g$ is at least
$m\varepsilon/(1 - m\varepsilon)$ and $t$ at least $m\,\tau\,(1 + g)$, for $m$ zero or at
least 1, in a format that contains $\tfrac12$.

**The two together** (`FoldGuarantee.v`, audited by hand: these statements are not generated).
For each fold and each order, if the bound kernel answers `ok` for a count $m$ that is at least
the count of the fold, then the result of the fold is within $g\sum_i\lvert v_i\rvert$ of the
exact sum, plus $t$ for a dot product. The count of a sum of $n$ elements is $n - 1$, and that
of a dot product of $n$ terms is $n$. These theorems are named `F_seq_bound` and
`F_lanes_bound`.

| Fold | Bound kernel | Count | From precision |
|---|---|---|---|
| `sum_1`, `sum_1_entry`, `sum_abs_1_entry` | `bound_sum_1` | $m \ge n - 1$ | 1 |
| `sum_2`, `sum_2_entry`, `sum_fast_2`, `sum_fast_2_entry`, `sum_abs_2_entry` | `bound_sum_2` | $m \ge n - 1$ | 3 |
| `dot_1` | `bound_dot_1` | $m \ge n$ | 1 |
| `dot_2` | `bound_dot_2` | $m \ge n$ | 4 |

These are statements of the real model, where nothing overflows. The step of each fold is a
kernel with a statement of its own (`StepKernels.v`).

**When an element is not finite, or an operation overflows.** A fold returns its result
through a finish, a kernel proved in the IEEE model (`IeeeFoldFinish.v`): the flag is true
exactly when the leading limb of the final state is finite, the result is then that state, and
otherwise every limb of the result is a NaN. What a true flag says about the whole loop is
proved for the generated models of the folds in the IEEE model (`proofs/gen/IeeeFoldModel.v`:
the generated IEEE models of the step, the combination and the finish, in the same two orders),
against the generated statements: `F_seq_ieee_correct` and `F_lanes_ieee_correct`
(`IeeeFolds.v`) have `F_seq_ieee_spec` and `F_lanes_ieee_spec` of
`proofs/gen/IeeeFoldStatements.v` as their types. For every fold and both orders, on any
elements (canonical pairs, for two limbs): if the flag is true, every element is finite, the
result is finite and is the result of the real model on the values of the elements, hence valid
and within the bound above; if the flag is false, every limb of the result is a NaN. So an
infinity or a NaN among the elements, or an overflow anywhere in the loop, cannot give a finite
wrong result. In the sequential order the state after every element was finite too, which the
generated statements do not say (`F_seq_ieee_facts`, a statement written by hand about the same
generated model).

The argument is one induction for all folds (`FoldTransfer.v`), from two facts about one
application of a step. The first, that a leading limb which is not finite stays not finite, is
a generated statement for every step and combination, `K_ieee_lead_spec`, proved as
`K_ieee_lead` (`IeeeFolds.v`); it is the rule that the generator checks on every listing, here
as a theorem. The second, that from a finite, valid state a finite leading limb means a finite
element and the values of the real model, is the bridge between the two models. For the steps
as kernels, the generated bridge statements, with the finiteness of every value the step
computes, and the correctness statements of the steps of two limbs are proved in `IeeeSteps.v`
(`K_ieee_bridge`, `K_ieee_correct`). The steps of the sums of the magnitudes have no generated
bridge statement (the straight-line programs those statements are written in have no magnitude):
their two facts are proved by hand in `IeeeFolds.v` (`sum_abs_entry_step_1_dead` and `_live`,
`sum_abs_2_entry_step_ieee_dead` and `_live`) and audited in step 3.

These theorems are audited by the generated audit of step 5 above: the description of a fold
names the file of its IEEE-model theorems, and that of a step or a combination names the
theorem of each of its IEEE-model statements. `F_seq_ieee_facts` and the facts about one
application of a step, whose statements are written by hand, are audited in step 3.

## Loops that write an array

A map writes one element for each element it reads: the sum and the difference of two arrays
(`add_k`, `sub_k`), `axpy_k` and `axpy_2_1` ($a\,x + y$), their `_entry` forms for arrays that
the program fills, the product by a number (`scale_k`) and by a power of two
(`mul_pow2_map_k`), eighteen in all. The generated model of a map `F` is the list of the
elements it writes, and its statement says of every element written what the statement of its
step says of one element: it is valid and within the step's bound of the exact value for its
own element. `F_correct` (`FoldMaps.v`) is the theorem of the step on every element; the steps
that are kernels of their own are proved in `MapSteps.v`.

These are statements of the real model. They say nothing of the order in which the loop runs
(the model has none: an element written depends on its own element only), of the mask the loop
returns, or of an array written over one it reads.

**The steps in the model with overflow** (`IeeeMapSteps.v`). Each of the sixteen steps that is
not a kernel of Milestone 1 (`add_2_2` and `sub_2_2`, the steps of `add_2` and `sub_2`, have
theirs already) has its generated bridge: from finite operands that satisfy its requirements, a
finite leading limb of its result means that every value it computes is finite and that the
result is that of the real model (`K_ieee_bridge`); for the eight of two limbs, its claims under
the same hypotheses (`K_ieee_correct`); and, for any operands, that a finite leading limb of its
result means a finite leading limb of every operand, the scalars included (`K_ieee_lead`, also
for `sub_2_2`). Each value of a program at an input position or before its leading limb is in
the cone of that limb, which is computed: the same theorems of `IeeeBridge.v` as for the steps
of the folds.

**The maps in the model with overflow** (`IeeeFoldMaps.v`). The generated model of a map in
this model (`proofs/gen/IeeeFoldModel.v`) is that of the scalar loop: the step on every
element, the mask, the and of the check of every element written (its leading limb is finite),
in the sequential order and in the lane order for every `W`, and, when the mask is false, a
second pass in which every element is replaced by what the check returns of it: itself when
its leading limb is finite, NaN in every limb otherwise. `F_seq_ieee_correct` and
`F_lanes_ieee_correct` have the generated statements as their types. For canonical elements
and scalars (of two limbs: finite and normalized, or an infinity and a zero, or two NaN; of
one limb, any value; a power of two, finite), entry by entry: if the leading limb returned is
finite, every limb of the scalars, of the element and of the element returned is finite, the
values are those of the real-model step on the values of the operands, and the claims of the
step hold of them; otherwise every limb returned is a NaN and the mask is false; and the mask
is true exactly when every leading limb returned is finite. So an infinity or a NaN among the
operands, or an overflow in a step, gives a NaN in that entry and a false mask, never a finite
wrong element, and the other entries keep their correct values. The proof writes the mask as
`forallb` of the check, in both orders (`fold_seq_and`, `fold_lanes_and`), and follows its two
values (`map_entries_mask_true`, `map_entries_mask_false` of `Folds.v`), entry by entry with
the theorems of the step: its leading limb, its bridge, and its claims (`K_entry`).

## The largest magnitude of an array

`norm_upper_1` and `norm_upper_2` return the largest magnitude of the elements of an array, or
a bound of it. They are folds of maxima: the state is the largest magnitude so far, with a mask
that no element was a NaN; the combination is a maximum computed by a comparison.

**In the real model** (`FoldNorm.v`): `F_seq_correct` and `F_lanes_correct` have the generated
statements as their types. With $V$ the largest magnitude of the elements ($0$ for an empty
array) and $r$ the result:

- one limb: $V \le r \le \mathrm{RU}(V)$, and since $V$ is a number of the format, $r = V$:
  the result is the largest magnitude itself;
- two limbs: $V \le r \le \mathrm{succ}(\mathrm{RU}(V))$, where $V$ is the largest magnitude of
  the exact values $x_0 + x_1$ of the elements: the result is at least the magnitude of every
  element, and at most one step above the smallest number of the format that is. It is the
  number next above the largest leading limb, and is never $V$ itself (`norm_upper_2_strict`).

The lane order returns the state of the sequential order (`norm_upper_k_lanes_seq`): the
combination is associative and commutative, and the zero state combined with itself is itself
(`fold_lanes_aci` of `Folds.v`). So here the two orders give the same result, not only the same
bound.

**With infinities, NaN and overflow** (`IeeeFoldNorm.v`): the finishes `norm_finish_1` and
`norm_finish_2` and the two folds in both orders have their generated IEEE-model statements
as types. If the flag is true, every element is finite, the result is finite, and it is the
result of the real model on the values of the elements, with the bounds above; if the flag is
false, the result is a NaN. A comparison with a NaN is false, so the maximum alone would lose a
NaN element: the mask keeps it, and the finish tests the mask.

Beyond the generated statements (written by hand, audited in step 3): the two orders return
the same result and the same flag on every input, NaN and infinities included
(`norm_upper_k_lanes_seq_ieee`); for one limb the flag is true exactly when every element is
finite (`norm_upper_1_seq_ieee_flag`); for two limbs, exactly when every leading limb is finite
and the step up from the largest of them is finite (`norm_upper_2_seq_ieee_flag`). So
`norm_upper_2` can answer with a false flag on an array of finite numbers, when the bound one
step above the largest leading limb would not be a number of the format. That the lane order
computes the state of the sequential order, and when exactly the flag is true, are also
generated statements, `F_orders_ieee_spec` and `F_flag_ieee_spec`, whose theorems
`F_orders_ieee_correct` and `F_flag_ieee_correct` are the lemmas above with their variables
bound; the fold's `ieee_theorem` names them with those of its orders, so step 5 audits them.

## The product of two polynomials

`conv_1` and `conv_2` write the coefficients of the product of two polynomials given by their
coefficients, $n_x$ of one and $n_y$ of the other: $n_x + n_y - 1$ coefficients, none when a
polynomial has none. In the generated model coefficient $j$ is the dot product (`dot_1`,
`dot_2`), in its sequential order, of a list of terms, `conv_terms xs ys j`, and the generated
statement says of every coefficient what the statement of the dot product says of that list:
the coefficient is valid and within the bound of the dot product of the sum of the products of
its terms. `conv_k_correct` (`FoldConv.v`) is the theorem of the dot product on the terms of
every coefficient.

The statement names the list of the terms and does not say what it is. That is proved beside
it (`FoldConv.v`, written by hand, audited in step 3): the terms of coefficient $j$ are exactly
the pairs $(x_i, y_{j-i})$ for $i$ from $\max(0, j - n_y + 1)$ to $\min(j, n_x - 1)$, in
increasing $i$ (`conv_terms_eq`, `conv_terms_count`), so the exact sum the coefficient is
compared with is the coefficient of the product as it is usually defined; every coefficient
has at least one term and at most $\min(n_x, n_y)$ (`conv_terms_nonempty`,
`conv_terms_length`); and if the bound kernel of the dot product answers `ok` for a count of at
least $\min(n_x, n_y)$, its two numbers bound the error of every coefficient (`conv_1_bound`,
`conv_2_bound`, from the theorems of [the two together](#sums-and-dot-products-of-arrays)).
Three of these facts are also generated statements, `conv_terms_eq_spec`,
`conv_terms_count_spec` and `conv_terms_length_spec`, whose theorems `conv_terms_eq_correct`,
`conv_terms_count_correct` and `conv_terms_length_correct` are those lemmas; the convolutions
name their file (`terms_theorem`), so step 2 audits them.

These are statements of the real model, as for a map. No theorem is about the product as a
polynomial (its value at a point).

**In the model with overflow** (`IeeeFoldConv.v`): `conv_k_ieee_correct` has the generated
statement as its type. Coefficient $j$ is the final state of the dot product, in its
sequential order, on the terms of $j$; the convolution keeps the and of the check of every
coefficient, and when it is false every coefficient is replaced by what the check returns of
it, as a map does. For canonical entries of the two polynomials, coefficient by coefficient:
if its leading limb is finite, every limb of every term is finite, the values are those of
the dot product of the real model on the values of the terms, and the conclusions of its
statement hold; otherwise every limb of the coefficient is a NaN and the mask is false; and the
mask is true exactly when every leading limb is finite. The proof reads the IEEE-model theorem of the dot product
(`dot_k_seq_ieee_correct`, about the finish of that state) on the state: the finish of a state
whose leading limb is finite returns it, with the flag true.

## Ball vectors

A ball vector is $N$ centers with one radius ([the design](../developer/design/milestone2.md#ballvector)):
`bv_add_k`, `bv_sub_k` and `bv_scale_k` write the centers of the result by the map of their
operation, record the largest magnitude $m$ of a center written (of its leading limb, for two
limbs), and compute the one radius by a radius kernel on $m$ and the scalars.

**The radius kernels** (`BvRadius.v`): `bv_add_radius_k` and `bv_scale_radius_k` have their
generated statements as types. They are the radius lines of `ball_add_k` and `ball_scale_k`
with $m$ in place of the magnitude of one entry's center, and their claim is that the radius
is a number of the format and at least $r_x + r_y + U\kappa\,m$ (sum and difference) or
$\lvert a\rvert r_x + U\kappa\,m + V$ (scaling), with $U$ and $V$ from the bound of the step
relative to its result and $\kappa = (1+u)^{k-1}$: the bound of the radius of the Ball
kernels (`Ball2.v`, `radius_2`) at $m$, for every $m \ge 0$ and radii $\ge 0$. These are
statements of the real model.

**The ball vectors in the real model** (`BvReal.v`): `F_correct` has the generated statement
of each of the six as its type. For nonnegative radii and valid centers (numbers of the
format, normalized pairs for two limbs), the radius is a number of the format and, entry by
entry, the center written is valid and the value of the operation on any members of the balls
of the operands' entries is within the radius of it. Entry by entry: the members' result is
within $r_x + r_y$ (or $\lvert a\rvert r_x$) of the exact result on the centers, which is
within $U\lvert z\rvert + V$ of the center written $z$ (the bound of the step, made relative
to its result); $\lvert z\rvert \le \kappa m$, because the record is the maximum of the
magnitudes (`maxc_seq_value` of `FoldNorm.v`) and a normalized pair is at most $(1+u)$ times
its leading limb; and the claim of the radius kernel at $m$ covers the sum. So no property of
the rounded radius lines as functions of $m$ is needed: that they are nondecreasing, which
makes the one radius the largest of the radii the Ball kernel would compute entry by entry, is
true but not proved.

**The ball vectors in the model with overflow** (`IeeeBv.v`): `F_seq_ieee_correct` and
`F_lanes_ieee_correct` have the generated statements of the six in their two orders as types,
each the conjunction of four lemmas (`F_O_ieee_v1` to `F_O_ieee_v4`, audited in step 3). For
canonical operands (a finite nonnegative radius with finite centers, or the radius
$+\infty$ with zero centers): the result is a finite ball vector or the whole space (zero
centers, radius $+\infty$), and the flag is true exactly when the radius is finite (V1);
entry by entry, the value of the operation on members of the operands' balls is in the ball
of the center written (V2); a finite radius means finite radii and scalar, the centers of
the real model and its radius (V3); and finite radii (and scalar) whose own sum, or
$\lvert a\rvert r_x$, is at most $2^{e_{\max}-2}$, with every entry within the same limit,
give a finite radius, for every length including zero (V4), from precision 2 (3 for the sums
of two limbs, the precision of their statements). The lane
order returns what the sequential order returns. The proof: when the flag is true, the
radius kernel's result is finite, so the record and every center written are, and the
lemmas of the maps and of the folds of maxima in this model give the values of the real
model, where `BvReal.v` applies; when it is false the result is the whole space. V4 is the
finiteness of the Ball kernels' radius (`IeeeBallFinite.v`) at the largest magnitude. At
precision 1, where the other clauses of one limb start, V4 would be false: with
$e_{\max} = 2$ a constant of the radius lines rounds up to $2^{e_{\max}}$, so every radius is
$+\infty$ or a NaN; the statements claim it from precision 2 (`finite_from=2`).

**The negation and the constructor** (`BvNegMake.v`, `IeeeBvNegMake.v`): every kernel of
`bv_neg_k` and `bv_make_k` and the four folds have their generated statements, in both models
and both orders, as types. The negation is exact: the centers are negated and the radius is
the operand's, so the ball of each center written is exactly the set of the negated members of
the operand's ball (`neg_ball_image`); a canonical operand has finite or zero centers, so the
result is the negated finite ball vector, or the whole space when the operand is. The
constructor returns the centers and the radius given (a guard, or a copy, and the radius
kernel $(r + 0) + (m - m)$ is $r$ for a finite largest magnitude $m$), and the whole space
exactly when the radius is negative, a NaN or $+\infty$ or a center (its leading limb) is not
finite: the radius kernel is finite only from a finite $m$ and a finite $r$, $m$ is finite with
the record's mask true exactly when every center is, and the finish tests the sign of the
radius (`bv_make_finish`). The leading limbs of `neg_2`, `bv_center_2` and
`bv_center_entry_2`, the steps of two limbs, are generated statements too, whose theorems their descriptions name
(`ieee_lead_theorem`, which a kernel of the extended domain may name when it has a leading-limb
statement): they are audited in step 5.

**The scaling by a power of two** (`BvPow2.v`, `IeeeBvPow2.v`): the two steps, the radius kernel
and `bv_mul_pow2_k` have their generated statements, in both models and both orders, as types.
With $c = 2^n$ and $N = \eta / (2u)$ the smallest normal number: each step scales the center as
`mul_pow2_step_1` or `mul_pow2_2` does, within $\eta/2$ (one limb) or $\eta$ (two limbs) of
$c\,x$, and its mask is true exactly when every scaled limb is zero or above $N$ in magnitude, in
which case the center is $c\,x$ exactly (`step_mask_k`: a rounded product above $N$ comes from a
product above $N$, which is a number of the format). The radius is $c\,r_x$ when the mask of every
entry is true and $c\,r_x$ is zero or above $N$, at least $c\,r_x$ always, and at least
$c\,r_x + \eta$ when some mask is false (two steps above the rounded $c\,r_x$); the largest
magnitude enters only as $m - m$, which is $0$ in the real model and a NaN for an infinite $m$ in
the IEEE model. So the one radius covers every entry, and under the conditions of `exact_when`
(every scaled limb and $c\,r_x$ zero or above $N$) the result is exactly $c$ times the operand: a
polynomial halved again and again keeps the radius $r/2^i$ exactly, until something underflows.
In the IEEE model a finite result is the real model's on the values, masks included; V4 holds
because under its conditions every scaled center and the radius lines stay below $2^{e_{\max}}$.

**The product of two ball vectors** (`BvConv.v`): the radius kernel `conv_radius` and
`bv_conv_k` have their generated statements of the real model as types. The radius: each of the
six first lines is one rounding of a nonnegative value, which loses at most a factor $1+u$ and
$\eta/2$; chained, with $g \le 1$, they leave the bound of the claim times $(1+u)^5$ plus at most
$(1+u)^5\eta/2 + 5(1+u)^4 m\,\eta/2$, which the last line covers: its factor
$\mathrm{RU}((1+u)^7)$, and its term $m\,\mathrm{RU}(4(1+u)^8\eta + \eta/(2u))$, in the normal
range for $m \ge 1$ (with no term, $m = 0$, the claim is $t \le r_z$). The requirement $g \le 1$ is
what a true mask of `bound_dot_k` gives (`bound_dot_k_at_most`: its listing tests $g$ against
$\mathrm{up}(1) = 1$). The fold: coefficient $j$ is within $g\sum\lvert c_x c_y\rvert + t$ of the
exact sum of the products of the centers of its terms (`conv_k_bound` of `FoldConv.v`, for the
count $m \ge \min(n_x, n_y)$ rounded up), and for members $x_i$, $y_k$ chosen independently in
their balls, the terms of the coefficient of the members are those of the centers term by term
(`conv_terms_Forall2`), each product within $\lvert c_x\rvert r_y + \lvert c_y\rvert r_x + r_x
r_y$ of the product of the centers (`member_product`), every center at most $(1+u)M$ (one limb:
$M$) with $M$ the largest magnitude of a leading limb, and at most $m$ terms: so the exact
coefficient of the members is within the radius's claim of the coefficient written
(`coef_bound`).

**The finish of the product in the model with overflow** (`IeeeBvConv.v`): `bv_conv_finish` has
its generated statement as type: the flag is true exactly when both masks (the convolution's and
the bound's) are true and the radius is finite, the result is then the radius, and otherwise a
NaN. (The statement was first printed without the two masks, "the flag is true exactly when the
radius is finite", which was false: a false mask of the convolution gives a false flag with a
finite radius. The generator now prints the masks of `if_all`, as it prints the one mask of
`if`.)

**The product in the model with overflow.** Its generated statement is one conjunction, V1 to
V4. For `bv_conv_1` it is proved (`bv_conv_1_ieee_correct` of `IeeeBvConvFinite.v`): the
description names the file and the generated audit checks it against the generated statement in
step 5. (A product of two BallVectors has one statement, `bv_conv_1_ieee_spec`, as a convolution
has; the generator's audit first named it `bv_conv_1_seq_ieee_spec`, a statement that does not
exist, and the theorem was checked in step 3 until the printer was mended.) For `bv_conv_2` it is
proved too (`bv_conv_2_ieee_correct` of `IeeeBvConvFinite2.v`, audited in step 5), under the
condition on the count as restated: as first printed its V4 was false (below). V1 to V3 are proved for both, as lemmas of their own in the
vocabulary of the statement (`bv_conv_k_ieee_v1`, `_v2`, `_v3` of `IeeeBvConv.v`, audited in step
3), for canonical operands,
infinite radii (the whole space) included: the result is a finite ball vector or the whole space,
with $n_x + n_y - 1$ coefficients (none when an operand is empty), and the flag is true exactly when
the radius is finite; for all members of the operands' balls, each entry chosen independently,
coefficient $j$ of their exact product is in the ball of coefficient $j$ written (the whole space
contains everything); and a finite radius comes from finite radii, with the coefficients and the
radius of the real model on the values, so that V2 is the real-model theorem read on the values.

**V4 of `bv_conv_1`** (`bv_conv_1_ieee_v4`): finite radii, $n\,(u/(1+u) + \eta) \le \tfrac1{16}$ with
$n = \min(n_x, n_y)$, $r_x r_y \le Q$, $(\lvert x\rvert + r_x)\,r_y \le Q$ for every entry $x$,
$(\lvert y\rvert + r_y)\,r_x \le Q$ for every entry $y$ and $n\,(\lvert x\rvert + r_x)(\lvert y\rvert
+ r_y) \le Q$ for every pair, $Q = 2^{e_{\max}-2}$, give a finite product, in every format of the
statement (precision at least 4, $e_{\max} > p$). Every value the IEEE model computes is shown at
most $\tfrac72 Q$, below the largest number $4Q(1-u)$, so that every operation returns its rounded
real result: the count $n \le 2^p$ is a number of the format; the bound's mask is true ($a \le
0.16 \le \mathrm{up}(\tfrac14)$, $g \le 0.3$), its $t$ at most $Q/4$ (the smallest normal number of
the constant of $tm$, times $n$, is at most $1/(32u) \le Q/16$); every state of the fused dot
product of a coefficient is within $(1+\varepsilon)^k \le \tfrac{16}{15}$ of a sum of at most $n$
products each at most $Q/n$; and with $P = (M_a + r_x)(M_b + r_y)$, the largest magnitudes being
attained, $P \le Q$ and $n P \le Q$ (the pairs' condition with both operands nonempty, an array's
own condition or the radii's otherwise), and the radius kernel stays at most $3.2\,Q$.

**V4 of `bv_conv_2` was false as first printed, and its claim is restated.** In a format of
precision $p \ge 8$ with $p < e_{\max} \le 2p - 7$, the condition on the count as first printed,
$n\,(4u^2 + \eta) \le \tfrac1{16}$, admits $n = 2^{e_{\max}}$, and every $n$ above the largest number
$\Omega = (1 - 2^{-p})\,2^{e_{\max}}$ makes the count rounded up overflow to $+\infty$;
`bound_dot_2(+\infty)` then has its mask false and the product is the whole space, although the
operands are finite and meet every condition. For instance $p = 8$, $e_{\max} = 9$ ($\eta =
2^{-14}$, $\Omega = 510$), both operands 511 entries $(+0, +0)$ with radii $+0$: $511\,(2^{-14} +
2^{-14}) = 511/8192 \le 1/16$, every other condition is $0 \le 2^{7}$, and the interpreter returns
1021 zero coefficients, the radius $+\infty$ and the flag false (with 510 entries the count is 510
and the product is finite). The condition now has the smallest normal number $\eta/(2u) =
2^{2 - e_{\max}}$ in place of $\eta$, $n\,(4u^2 + \eta/(2u)) \le \tfrac1{16}$, which bounds $n$ by
$2^{e_{\max} - 6}$ whatever the precision, so that the count is a number of the format; in that
format it admits $n \le 7$. `binary32` and `binary64` admit exactly the same counts under both forms
(up to $2^{42} - 1$ and $2^{100} - 1$: the $4u^2$ is what bounds them).
`test_bv_conv.Interp.test_the_count_overflowed` keeps the counterexample.

**V4 of `bv_conv_2`** (`bv_conv_2_ieee_v4`), in the manner of one limb: finite radii, $n\,(4u^2 +
\eta/(2u)) \le \tfrac1{16}$, and the conditions on the radii, the entries and the pairs as for
`bv_conv_1` with each entry's value $x_0 + x_1$, give a finite product in every format of the
statement (precision at least 4, $e_{\max} > p$). The count: $n \le 2^{e_{\max}-6}$, so $m$, $n$
rounded up, is finite and at most $(1+2u)\,n \le \tfrac98 n$ (`count_bounded`), and $m\,4u^2$ and
$m\,\eta/(2u)$ are at most $\tfrac9{128}$. The bound's mask is true ($a \le 0.115$, $g \le 0.23$) and
its $t$ at most $\tfrac14$. The coefficients: each step of the dot product of two limbs is `mul_2_2`,
finite when the exact product is at most $2^{e_{\max}-1}$ (`IeeeMul22.v`), then `add_2_2`, finite
when both leading limbs are at most $\tfrac54 Q$ (`add_2_2_values_finite_wide`: the bounds of
`IeeeAdd22.v` with $\tfrac54 Q$ for $Q$, which precision 4 still allows); every state of the real
model is within $(1 + 4u^2)(1 + 3u^2/(1-4u))^{k-1} \le \tfrac{65}{64}\cdot\tfrac{16}{15}$ of a sum of
at most $n$ products each at most $Q/n$, so its leading limb is at most $1.16\,Q$, and the leading limb
of each product at most $1.09\,Q$; so every IEEE state is finite and the real model's
(`dot_2_forward`). The radius: the largest leading limbs are at most $(1+u)$ times their entries'
magnitudes, so $P \le (1+u)^2 Q$ and $m P \le \tfrac98 (1+u)^2 Q$, and the radius kernel stays at most
$3.35\,Q$. The theorem of the generated statement, `bv_conv_2_ieee_correct`, is V1 to V3 of
`IeeeBvConv.v` with V4.

## The accumulator

`Accumulator<T, k>` keeps a running sum $s$ of $k$ limbs, a running sum $a$ in `T` of the
magnitudes of the leading limbs of what was added, and a count
([the design](../developer/design/milestone2.md#the-accumulator)). Its state kernels are
proved against their generated statements in both models: `acc_add_k` (one term),
`acc_mul_k` (one product) and `acc_merge_k` (another accumulator's state) return the next
$s$ with the claims of `add_1_1`, `add_2_2` or the step of the dot product, and the next $a$
as the rounding to nearest of its value (`AccKernels.v`); in the IEEE model each output
group's claims hold where its own leading limb is finite (`IeeeAccKernels.v`).

The radius `acc_radius_k`, from $a$, a count $m$ (0 or at least 1) and the two numbers of
`bound_dot_k(m)`, is proved in both models too: its result $r$ is at least
$g\,(1+u)^2(1 + m u + 2m^2u^2)(a + m\eta/2) + t$ for every $m$, and when its mask is true,
$m u \le \tfrac12$. The proof needs nothing of the format beyond $p \ge 2$: each of its
roundings is in the normal range, or is covered by the constant added in the last line. In
the IEEE model a finite $r$ is the real model's $r$, and the mask the real model's
(`acc_radius_1_real`).

**What a user of the accumulator relies on** (`Accumulator.v` in the real model,
`IeeeAccumulator.v` in the IEEE model; written by hand and audited in step 3). A history of
an accumulator is a tree: `add` and `add_product` add a term to a history, and `merge` joins
two histories, each of which may contain merges. For every such history whose elements are
numbers of the format (normalized pairs for two limbs), with $n$ the number of terms, $s$
the running sum, $a$ the sum of magnitudes and $\Sigma$ the exact sum of the terms ($x$ for
an `add`, $x y$ for an `add_product`):

- $\sum_i \lvert x_i y_i\rvert \le (1+u)^{n+2}\,(a + n\eta/2)$ (`acc_2_terms_mags`; for one
  limb with $(1+u)^n$, `acc_1_mags`): the magnitudes the kernels add are those of the leading
  limbs, each rounding of a nonnegative sum loses at most a factor $1+u$, and $\eta/2$ only in
  a fused multiply-add, and a merge of two histories of $n_1, n_2 \ge 1$ terms costs one
  factor for $n_1 + n_2$ terms;
- $\lvert s - \Sigma\rvert$ is within the statement of `dot_k` for $n$ terms, whatever the
  shape of the tree (`acc_1_error`, `acc_2_error`): the history is mapped to a tree of the
  summation theorem, of height at most $n - 1$ for two limbs and $n$ for one;
- with $(g, t)$ from `bound_dot_k(m)` and $r$ from `acc_radius_k(a, m, g, t)`, for $m$ a
  number of `T` that is 0 or at least 1 and at least $n$, in a format that contains
  $\tfrac12$, when both masks are true:
  $\lvert s - \Sigma\rvert \le g\sum_i\lvert x_i y_i\rvert + t \le r$
  (`acc_1_chain`, `acc_2_chain`; the final statements `acc_1_bound`, `acc_2_bound`).

In the IEEE model, for elements whose limbs are finite: if the running sum and $r$ are
finite and both masks are true, then every state on the way was finite and had the values
of the real model, and the same bound holds (`acc_1_ieee_bound`, `acc_2_ieee_bound`). A true
mask of `acc_radius_k` means a finite $a$ (`acc_radius_1_ok_finite`). Not proved: what the
header does when a value is not finite or a mask is false (it returns the whole line), the
count as a machine integer and its conversion to `T`, and that the header calls the kernels
in this way.

## The four-limb sum

The sum and the difference of the experimental `Expansion<T, 4>`
([The experimental header](../getting-started/guarantees.md#the-experimental-header)), `add_4_4` and
`sub_4_4`, are proved in a way of their own: by certificates that a program outside Rocq finds and
Rocq checks. The kernel is a network of 13 TwoSum, 14 Fast2Sum and 4 rounded sums (Zhang and Aiken's,
from MultiFloats.jl); proving its bound by hand, value by value, as for two limbs, is out of reach.

**The proof, in plain terms.** Each value of the network is described by a few integers: its sign,
the exponent of its leading bit and of its last bit, and whether it is exactly a power of two
(`proofs/theories/AbsAttr.v`). What rounding to nearest says about a sum of two numbers, and what
TwoSum and Fast2Sum say about their two results, is written as clauses over those integers:
constraints of the form "this exponent is at most that one plus a constant", combined with "and"
and "or" (`AbsClauses.v`), each one proved to hold of every run of the network over the real numbers,
for every precision from 3 bits on (`AbsFacts1.v`, `AbsFacts2.v`, `AbsSound.v`, `AbsSem.v`). The
bound of the sum then follows from 21 facts, each of the form "these clauses together with the
negation of the fact are contradictory": that each Fast2Sum is exact, that the result is normalized,
and that each dropped rounding error is small (`Add44Top.v`); one of them holds only from a
precision of 18 bits, hence the kernels' minimum precision. A solver outside Rocq
(`experiments/expansion4/cpp/`) finds, for each fact, a certificate of that contradiction: a list of
steps, each a clause that follows from the earlier ones by unit propagation or a cycle of
constraints whose sum is negative. Rocq checks each certificate with a checker proved sound
(`DlCheck.v`, `AbsRefute.v`): if the checker accepts, the clauses are contradictory, whatever the
solver did. The solver is not trusted; the checker is proved, not trusted.

**Compact certificates, checked as decoded.** The certificates are stored compressed
(`proofs/theories/certs/Add44Cert_NAME.v`, 21 files, 12.9 MB): each is a string, the steps without
the hints of unit propagation, with a range coder. The certificate of a file, `cert_NAME`, is an
untrusted decoder (`DlDecode.v`) applied to that string: it finds the hints again by unit
propagation and returns the full certificate, a list of steps. The lemma of the file says that the
proved checker accepts `cert_NAME`, and Rocq's virtual machine computes both, the decoding and the
check, in one run (`vm_cast_no_check`); nothing is written out. A wrong string or a wrong decoder
can only make the build fail, never prove something false: the checker accepts only a list that
refutes its goal, whatever list the decoder returns. The certificate files are written by
`experiments/expansion4/cpp/run_e3.sh` from the solver's output; the build checks them as they
are, so the solver and the scripts are needed only to make them again.

**What is trusted in addition.** For these two kernels, and no other proof of Kairn:

- **Rocq's virtual machine**, which decodes and checks the certificates (the owner's decision of
  2026-12-15);
- **Rocq's built-in 63-bit integers, strings and arrays**, which the decoder uses for speed: their
  implementation in Rocq's kernel and its virtual machine (the owner's decision of 2026-12-16).
  Since the decoder is in the proof, `Print Assumptions` lists 18 of these primitives beside the
  axioms of the theorems that rest on the certificates; the audit allows them to those theorems
  alone, named one by one ([The primitives of the four-limb sum](#the-primitives-of-the-four-limb-sum)).

Why: checking each certificate as decoded takes 1,358 s of processor time for the 21, from 9 s to
288 s and at most 1.9 GB a file (*measured* on the Linux test machine); the earlier form of the
certificates, which wrote each one out as a plain term before checking it and so kept the
primitives out of the proofs, took 8,700 to 9,500 s, and up to 12.7 GB of memory for one file, so
that the CI's runner (16 GB) could build them only one at a time, in about three hours. The decoder
itself needs no trust: whatever it returns, the checker, proved sound, decides. So the trusted base
of these two kernels is Rocq's kernel, its virtual machine, the primitives' implementation and the
four axioms, and the checker's soundness theorem covers everything the virtual machine checks
([Trusted base](../developer/design/phase0/verification.md#trusted-base)).

**The link to the kernel description.** The network the abstraction is about is a list of gates
(`Add44Value.v`, `add44_gates`); the generated model of the kernel (`proofs/gen/Model.v`,
`Model.add_4_4`, printed from `gen/kernels/add_4_4.kernel`) is proved to compute it, by a symbolic
run that names the result of each call (`NetProg.v`, `Add44.v`, `add_4_4_grun`), and the generated
program of the IEEE model (`IeeeModel.add_4_4_prog`) is proved to be the network's program
(`IeeeAdd44.v`, `add_compile`, by computation). Nothing is transcribed by hand and compared by
testing.

**In the IEEE model** (`IeeeAdd44.v`): if the four limbs of the result are finite, every operation of
the kernel is finite and the result is that of the real model, so within the bound
(`add_4_4_ieee_bridge`, `add_4_4_ieee_correct`); the leading limb alone would not do, because 13
values of the network reach only the later limbs. If the leading limbs of the operands are at most
$2^{e_{\max}-2}$, every operation is finite (`add_4_4_ieee_finite`): the sum of the magnitudes of
the network's registers grows by at most one unit in the last place of the largest numbers per gate,
because each Fast2Sum of the network is exact (proved from the certificates). The same holds for `sub_4_4`, the sum
with $-y$. The audit prints the assumptions of all these, the generic ones and their instances at
`double` ($p = 53$, $e_{\max} = 1024$) and `float` ($p = 24$, $e_{\max} = 128$)
(`proofs/audit/HandAudit.v`).

**What it costs.** The certificates add about a sixth to the time of `make -C proofs` with four
processes ([above](#check-them-yourself)); the numbers are in the
[decisions log](../developer/design/phase0/decisions.md) entries of 2026-12-15 and 2026-12-16.

## What a proof does not cover

A checked proof establishes its statement, nothing more. It does not show that the statement says
what was meant, which is why every reference page prints the Rocq statement next to the plain one.
It does not cover the generator, which prints the Rocq model and the C++ from one description and
must print both faithfully, nor the compiler, the hardware and the floating-point environment. The
tests are aimed at those
([Testing](../developer/testing.md), [Trusted base](../developer/design/phase0/verification.md#trusted-base)).
The proofs of the four-limb sum and difference also trust Rocq's virtual machine, which decodes and
checks their certificates, and Rocq's built-in integers, strings and arrays, which the decoder uses
([above](#the-four-limb-sum)).

The kernels of $k$ limbs for every $k$ add to what must be trusted. The kernels of one size are
listings, printed line for line into Rocq and into C++. The kernels of every size are printed from a
description with loops: into Rocq as functions that recurse on the list of limbs, which the proofs
are about, and into C++ as a template whose recursions the compiler unfolds at a fixed size. That
the C++ computes what the Rocq functions compute rests on three things, each checked once for all
kernels and all sizes rather than per kernel: the twenty or so constructs of the description
language, each with one meaning in Rocq and one in C++; the lane projection, which prints a kernel
written on both bounds of an interval once per bound in Rocq, while the C++ computes both bounds in
one register (they agree because every C++ operation treats its two lanes separately); and the lazy
lowering, which in C++ computes a value only on the path that uses it, so that the slow paths run only
when taken (the values have no side effects, so this changes no result). The tests compare the C++
with the generator's listings bit for bit at 2 to 8 limbs
([Every number of limbs](../developer/design/upward-k.md#what-is-new-to-trust)).
