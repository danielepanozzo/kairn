# Kairn C++ API

These pages list the classes, functions and macros of Kairn's public headers,
`include/kairn/*.hpp`, with the comments written in them; Doxygen generates them. Include
`kairn/kairn.hpp` for the numbers, the balls, the intervals and the rest it includes; the headers it
does not include (`kairn/packed.hpp`, `kairn/soa.hpp`, `kairn/batch.hpp`, `kairn/ball_vector.hpp`,
`kairn/upward.hpp`, `kairn/upward2.hpp`, `kairn/upward4.hpp` and `kairn/upward_k.hpp`) are included
on their own. Everything is in namespace `kairn`, the operations without the fix-up of infinities and
NaN are in `kairn::finite`, and the opt-in round-up intervals of `kairn/upward.hpp` (one limb,
`Interval<T>`), `kairn/upward2.hpp` (two limbs, `Interval<T, 2>`), `kairn/upward4.hpp` (four limbs,
`Interval<T, 4>`) and `kairn/upward_k.hpp` (three limbs and five or more, `Interval<T, K>`), the last
three GCC and Clang only, are in `kairn::upward`. Those headers require
the rounding mode upward set by `kairn::upward::Scope` and the options of their concept page (GCC and
Clang `-frounding-math`, MSVC `/fp:strict`); their scopes, `pass()`, their functions on arrays and
`self_test()` have internal linkage, and are listed under
`kairn::upward::anonymous_namespace{upward.hpp}` (the functions on arrays of two limbs under
`kairn::upward::anonymous_namespace{upward2.hpp}`, of four limbs under
`kairn::upward::anonymous_namespace{upward4.hpp}`, of `K` limbs under
`kairn::upward::anonymous_namespace{upward_k.hpp}`), where a program names them `kairn::upward::Scope`
and so on; the operators and functions of two, four and `K` limbs are `static`, of internal linkage
too. The namespaces `kairn::detail`, `kairn::gen` and `kairn::upward::detail`, and the
generated kernels of `include/kairn/gen/`, are not part of the interface and are not listed.

The comment of each operation names the kernel it calls. What that kernel requires, what is
proved about it and with which theorem, and what the brute-force runs measured, are on the
kernel's page of the [reference](../reference/). The rest of the documentation is on the
[site](../) these pages are part of.
