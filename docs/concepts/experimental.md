# The removed experimental headers

!!! warning "Removed in versions 0.6.0 and 0.7.0, with no alias"

    The headers of `kairn/experimental/` are no longer in the library: `upward2.hpp` and
    `upward2_arrays.hpp`, the experimental intervals of two limbs rounded upward (version 0.5.0,
    removed in 0.6.0), and `upward4.hpp` and `upward4_arrays.hpp`, the experimental intervals of four
    limbs (versions 0.5.0 and 0.6.0, removed in 0.7.0). With them went the directory
    `kairn/experimental/` and the macro `KAIRN_EXPERIMENTAL_UNVERIFIED` that opened it. **This is a
    breaking change**: a program that includes one of them no longer compiles, and there is no alias.
    The library's round-up intervals of two and four limbs replace them, over generated kernels that
    are all proved ([The round-up interval](upward.md)).

The experimental headers were EXPERIMENTAL and NOT VERIFIED: written by hand, with no kernel, no
claim and no proof, and on `main` by the owner's decision recorded on 2026-11-28, so that clients
could experiment while the proofs were worked on. They were the one stated exception to the rule that
every shipped bound is machine-checked; that exception is gone with them.

## Moving a program

**Two limbs** (since 0.6.0): `kairn::experimental::upward2::Interval` is
`kairn::upward::Interval<double, 2>` of `kairn/upward2.hpp` ([Two limbs](upward.md#two-limbs)).

**Four limbs** (since 0.7.0): a program that included `kairn/experimental/upward4.hpp` includes
`kairn/upward4.hpp` instead, through the CMake targets `kairn::upward` and `kairn::fma` as before, no
longer defines `KAIRN_EXPERIMENTAL_UNVERIFIED`, and names `kairn::upward::Interval<double, 4>` and
`kairn::upward::View<double, 4>`; the functions on arrays are `kairn::upward::add`, `sub` and `mul`
([Four limbs](upward.md#four-limbs)). Every kernel of four limbs is proved, so no operation needs the
marker `kairn::unverified`. The type keeps the header's rules: GCC and Clang only (MSVC is refused),
`double` only, every operation that rounds inside a `kairn::upward::Scope`. The conversions from and
to the default `Interval<double, 2>` are `kairn::upward::from_interval<4>(x)`, inside a scope, and
`kairn::upward::to_interval(y)`, outside every scope.

## What differs from the four-limb header

The networks differ, so results may differ in their last bits; every result contains the exact
range, as the proofs say. Three differences are larger:

- **Deep cancellations.** The header's sum took an exact path, on integers, when its result cancelled
  more than 48 bits of its operands. The type's sum has no such path (a fallback built only from
  operations that the proofs can express replaced it), so after a cancellation of a whole limb its
  result can be much wider than the header's was, relative to the result, while its excess stays of
  the order of $u^5$ times the operands (a few times that, as measured; at most 66176 times
  $u^4\lvert v\rvert + u^5(\lvert x\rvert + \lvert y\rvert)$, as proved in the real model:
  [Four limbs](upward.md#four-limbs), "How wide a sum is"). `width` and
  `radius`, which are such sums, are no longer slow on narrow intervals, where the header took its
  exact path, and can be wider there.
- **The products' slow path.** Where a product's leading products are not finite and below the
  largest finite `double` in magnitude (an operand empty or unbounded, $0 \cdot \infty$, an
  overflow), the type takes the one-limb product of the heads, each bound padded with three zeros, as
  two limbs does: such bounds have one-limb accuracy.
- **The time.** The type's sums take 0.89 to 0.96 of the header's time on an AMD EPYC 7452 and 1.14
  times on an Apple M3 Max, its products 1.04 to 1.37 times, its square 1.64 to 2.09 times
  ([the speed gate](../developer/results/bench-upward.md#four-limbs), which gives each entry and its
  cause).

## The record

The four-limb experiment's design and measurements are in the experiment's
[README](https://github.com/danielepanozzo/kairn/blob/main/experiments/upward4/README.md), and the
header's source in the history of the repository (version 0.6.0). The two-limb experiment's proof
probe stays under `experiments/upward2/proofs/` as history, and the CI does not build it. What is
proved of the library's types is on the [proofs page](../proofs/index.md).
