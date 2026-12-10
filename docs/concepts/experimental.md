# Four limbs rounded upward (experimental)

!!! warning "The experimental four-limb header has been removed"

    The headers that this page described, `kairn/experimental/upward4.hpp` and
    `kairn/experimental/upward4_arrays.hpp` (EXPERIMENTAL, NOT VERIFIED, opt-in, in versions 0.5.0
    and 0.6.0), are no longer in the library, and there is no alias. The round-up interval of four
    limbs is now `kairn::upward::Interval<double, 4>` in `kairn/upward4.hpp`, beside the types of one
    and two limbs of the [round-up interval](upward.md), its operations computed by kernels generated
    from listings (`include/kairn/gen/upward4.hpp`). **None of those kernels is proved yet**: every
    operation of the type compiles only with the marker `kairn::unverified` on an operand, as an
    unproved kernel of one or two limbs does, and the marker comes off an operation when its kernel's
    proof lands. This page will describe the type; until then, the header's opening comment says what
    it has and what it lacks, and the design page
    [Four limbs rounded upward, for every number of limbs](../developer/design/upward-k.md) has the
    plan, its steps and the measurements of the generated kernels against the removed header.

A program that included the experimental header includes `kairn/upward4.hpp` instead, through the
CMake targets `kairn::upward` and `kairn::fma` as before, no longer defines
`KAIRN_EXPERIMENTAL_UNVERIFIED`, names `kairn::upward::Interval<double, 4>` and
`kairn::upward::View<double, 4>`, and writes `kairn::unverified` on an operand of each operation
(the functions on arrays are `kairn::upward::add`, `sub` and `mul`). The type keeps the same rules:
GCC and Clang only (MSVC is refused), `double` only, every operation that rounds inside a
`kairn::upward::Scope`.

One difference is known. The experimental header's sum took an exact path when its result cancelled
more than 48 bits of its operands; the generated sum has no such path, so under deep cancellation its
result (and `width` and `radius`, which are such sums) contains the exact one but can be much wider
than the removed header's was.

The record of the experiment, its design and its measurements, is the experiment's
[README](https://github.com/danielepanozzo/kairn/blob/main/experiments/upward4/README.md).

## What is machine-checked so far

Nothing of the four-limb type yet: its kernels are generated with the status "not proved", and the
proofs page lists which kernels of the library are proved ([proofs](../proofs/index.md)). The plan of
the proofs is the design page [Four limbs rounded upward, for every number of limbs](../developer/design/upward-k.md).
The proofs of two limbs are the library's; the two-limb experiment's earlier proof probe stays under
`experiments/upward2/proofs/` as history, and the CI does not build it.
