# The round-up interval

**This header requires compiler options and scopes.** A file that includes `kairn/upward.hpp` is
compiled with `-frounding-math` (GCC and Clang) or `/fp:strict` (MSVC), which the CMake target
`kairn::upward` adds, and every operation of the header that rounds runs inside an upward scope of
the header, a `kairn::upward::Scope` or the one that each function on arrays holds, which sets the
rounding mode upward. The default types of Kairn do not change in any way: they round to nearest,
never change the floating-point environment, and need no option
([The floating-point environment](environment.md)).

`kairn/upward.hpp` is an opt-in alternative to `Interval<T, 1>`, the interval of one limb, used
only for speed: one interval of `float` or `double` kept as two numbers in one SIMD register and
computed under the rounding mode upward. `kairn/kairn.hpp` does not include it. Its interface, in
namespace `kairn::upward`, is the interval type `Interval<T>`; the functions on arrays, on views
`View<T>` of two plain arrays; the scopes `Scope` and `NearestScope`; `pass()`; and `self_test()`
([The interface](../developer/design/upward.md#the-interface), in the design page; the
[reference](../reference/index.md#the-round-up-interval) has every operation, with the kernel it
calls). This page says what it is for, how its intervals are stored, what a program must
guarantee for its results to hold, how it differs from the default interval, and what its checks
see and do not see.

The intervals of two and four limbs of `float` or `double` computed the same way,
`kairn::upward::Interval<T, 2>` and `kairn::upward::Interval<T, 4>`, are in
`kairn/upward2.hpp` and `kairn/upward4.hpp`, and those of three and of five or more limbs,
`kairn::upward::Interval<T, K>`, in `kairn/upward_k.hpp`, with these scopes and options
([Two limbs](#two-limbs), [Four limbs](#four-limbs), [Any number of limbs](#any-number-of-limbs));
the rest of this page is about one limb but where those sections say otherwise. The four-limb type
replaced the experimental four-limb header of versions 0.5.0 and 0.6.0, removed in 0.7.0
([The removed experimental headers](experimental.md#the-removed-experimental-headers)).

## What it is for

For intervals of one limb in a hot loop, where the default interval's bounds cost more than the
operations they round: the default types compute each bound rounded down or up under rounding to
nearest, in several operations, because they never change the mode
([What they cost](enclosures.md#what-they-cost-and-how-wide-they-are)). Under the mode upward the
hardware rounds both bounds in the direction that widens the interval, and the two are computed
together: a sum is one vector addition, a difference one addition and one exchange of the two lanes,
a negation one exchange, and a product four vector multiplications and three maxima, with
selections for the special cases and no branch ([The kernels](../developer/design/upward.md#the-kernels)).
A sum and a product, next to the same with the default interval:

```cpp
--8<-- "docs/examples/cpp/concepts_upward.cpp:scope"
```

```text
--8<-- "docs/examples/cpp/concepts_upward.txt:2:5"
```

The two types give the same bounds here; they always do for sums, differences and the exact
operations, and for products wherever no product of finite bounds is nonzero and below
$2^{2p-1}\eta$, where the default product may be one number of `T` wider. The program is
[`docs/examples/cpp/concepts_upward.cpp`](https://github.com/danielepanozzo/kairn/blob/main/docs/examples/cpp/concepts_upward.cpp),
which ctest builds with `kairn::upward`, with the build's flags and under each contraction setting
of the compiler but MSVC's, and whose output it compares with the text on this page each time
(`api.example.concepts_upward`).

How much faster, measured on the shipped header on the two test machines
([Benchmarks](../developer/results/bench-upward.md#1-the-type-against-the-default-interval)): in a
loop inside one scope a sum of `double` was 2.5 to 7.5 times faster than the default
`Interval<double, 1>`'s, a product 4.3 to 8.5 times, and a 3 by 3 determinant of differences, the
filter of an orientation test, 8.4 to 22 times. Converting from and to the default interval inside
the loop gives most of that back (a sum 1.2 to 1.7 times faster, a product 1.8 to 3.9 times): keep
the values in the round-up type across a computation.

A typical use is a *filter* that decides a sign: an expression evaluated on intervals whose result
excludes zero has a known sign, and only the cases where it does not fall back to something slower
and exact:

```cpp
--8<-- "docs/examples/cpp/concepts_upward.cpp:filter"
```

```text
--8<-- "docs/examples/cpp/concepts_upward.txt:8:8"
```

The third call is $a = 1 + 2^{-52}$, $d = 1 - 2^{-52}$, $b = c = 1$: $ad - bc = -2^{-104}$, and the
interval of $ad$ rounded outward, $[1 - 2^{-53}, 1]$, contains $bc = 1$, so the result's interval
contains zero and the sign is the program's to find another way.

What it does not have: a midpoint, a radius, `mid_rad`, `split`, conversions to or from a `Ball`,
and bounds of two limbs, since each of them needs rounding to nearest. A program converts to the
default interval for those, in a `NearestScope` or outside an upward scope
([below](#a-nearestscope-inside-a-scope)).

## How an interval is stored

The interval $[a, b]$ is the pair $(u, n) = (b, -a)$: lane 0, first in memory, the upper bound, and
lane 1 the lower bound negated. Under the mode upward both lanes then round in the direction that
widens the interval, since rounding down is rounding up of the negation,
$\mathrm{RD}(t) = -\mathrm{RU}(-t)$. The empty set is $(\mathrm{NaN}, \mathrm{NaN})$ and the whole
line $(+\infty, +\infty)$; the members are real numbers, as for the default interval, so
$[1, +\infty]$ does not contain $+\infty$. Lane 0 is the upper bound because that is the order in
which the first client stores the two numbers, so that such pairs can be passed in as they are
([The stored pair](../reference/upward.md#the-stored-pair) has the table of states).
`Interval<T>::from_limbs(p)` reads the pair $(p_0, p_1) = (u, n)$ in one load, and `to_limbs(p)`
writes it in one store; the round trip gives every bit back. What `from_limbs` is given must be a
canonical state, as an operation returns it: the empty set with both lanes quiet NaNs, or no NaN
lane, no lane $-\infty$ and $-n \le u$; a checked build checks it ([Checks](#checks)).

The conversions from and to the default `Interval<T, 1>`, the constructor
`kairn::upward::Interval<T>(x)` and `x.to_interval()`, are exact (a negation and selections) and
keep the set; neither is implicit, and only the sign of a zero bound can differ
([Conversions](../developer/design/upward.md#conversions)).

## What the program guarantees

The header's results are what the statements of its kernels say only where the program does the
following ([What the program guarantees](../developer/design/upward.md#what-the-program-guarantees),
in the design page).

1. **The options.** GCC and Clang: `-frounding-math`. MSVC: `/fp:strict`, which excludes
   `/fp:contract`. Every file that includes the header is compiled with them, and so is the
   program's own code in that file. They are the program's responsibility, by the owner's decision
   of 2026-11-24. The refusals of the default types hold as well: no fast-math, no
   finite-math-only, no reassociation
   ([Contraction and fast-math](environment.md#contraction-and-fast-math)). Both options are ones
   the default types accept, so a file may use the two kinds of interval.
2. **The mode only through the header's scopes.** Every operation that rounds runs inside a
   `kairn::upward::Scope`, or inside a function on arrays, which holds a scope of its own. The mode
   is never set by hand around the header's operations, with `fesetround`, `_mm_setcsr` or
   `_controlfp_s`: on GCC and Clang the header's barriers keep its operations in order with the
   scopes' own barriers, not with an arbitrary call, and on MSVC the scope is what makes the
   operations right ([MSVC](#msvc)).
3. **One set of options per program.** The files of a program that use the header are built with
   the same options. Every function of the header whose result can depend on the options has
   internal linkage, so that each file runs its own copy; that does not cover a function of the
   program's own that is inline and included in files built differently, of which the linker keeps
   one copy for all of them. The class `Interval<T>` and `View<T>` have external linkage, so that
   files pass intervals to one another; the member functions of `Interval<T>` compute only exact
   operations, whose results do not depend on the options.
4. **Each thread holds its own scope.** The mode belongs to the thread. A thread started inside a
   scope inherits the mode on some systems and not on others; the header never relies on it.
5. **Other code inside a scope runs under the mode**: the program's own arithmetic, the C library's
   mathematical functions, and the default Kairn types, whose kernels assume rounding to nearest. A
   program calls the default types inside a `NearestScope` ([The scopes](#the-scopes)). A build with
   `KAIRN_CHECKS` reports a default type called under the mode upward, and so does the check that
   the default functions on arrays make in every build, but for the two that compute no sum
   ([The checks](environment.md#the-checks)).

### Code next to a scope's boundary

The header's barriers order its own operations against its scopes. Code without them can still be
moved across a scope's boundary by the compiler: an operation of the program, or of a default type,
whose operands are already in registers may be computed before a `NearestScope` begins, so under the
mode upward, or before an upward scope ends while the program meant it after. So a program brings
values **into a `NearestScope`**, and **out of an upward region**, through memory, `to_interval()` or
`kairn::upward::pass()`:

- `kairn::upward::pass(v)` returns `v`, the same bits, after a barrier (on MSVC, after the refresh
  of the most recent scope that wrote the mode), so that a computation on its result happens after
  the most recent boundary of a scope; for a `T`, a default `Interval<T, 1>` and the round-up
  interval;
- `to_interval()`, the conversion to the default interval, puts a barrier on its results, so that a
  default interval converted inside a `NearestScope` is computed on there.

The header promises nothing more about code without barriers that shares a function with a scope;
the self-check probes both directions in its own shapes ([The self-check](#the-self-check)), and
its advice says when a computation of the default types right after an upward scope came out as if
computed inside it.

The movement is real. The tests `api.upward.moves` probe it in more shapes, at every optimization
level ([Testing](../developer/testing.md#code-next-to-a-scopes-boundary)). With the options, when
the values crossed the boundary in registers: GCC 13 and GCC 16, from `-O1` on, computed once a sum
of the program, or of an `Expansion<T, 1>`, that the program wrote on both sides of a boundary, and
computed a sum that does not change in a loop once, before the loop, although each iteration held
its own scope; MSVC 19.52, from `/O1` on, did the second, for a `Scope` and for a `NearestScope` in
each iteration; Clang 18 and Apple clang 21 moved nothing. No compiler moved a computation whose
values crossed the boundary through memory, `to_interval()` or `pass()`, at any level, and none
moved an operation of the header.

## The scopes

`kairn::upward::Scope` sets the rounding mode upward for its lifetime, and
`kairn::upward::NearestScope` sets it to nearest; each restores what it found when it ends. Both
have internal linkage, so that each file compiles its own, and neither can be copied or moved.

- **On entry** a scope reads the control register (MXCSR on x86-64, FPCR on AArch64) and writes it
  only when something must change: the mode, and flush to zero and denormals-are-zero, which it
  turns off. It also makes the C library's mode (`std::fegetround()`) the same, so that the
  program's own code sees that mode: on AArch64 the register is the C library's state, and on x86-64,
  where the C library may keep its own, the scope calls `std::fesetround` when it reports another
  mode. Then a barrier; on MSVC, the refresh of [MSVC](#msvc); and, in a checked build, when an
  upward scope wrote the mode, the check that the file's build honors it ([Checks](#checks)).
- **On exit**, a barrier, then the register and the C library's mode restored as the entry found
  them, but for the exception flags raised inside, which are kept (on AArch64 they are in FPSR,
  which no scope touches); on MSVC, the refresh again when the exit wrote the register.
- On a target with neither register the scope sets the C library's mode alone, and leaves flush to
  zero as it is.

A scope inside one of the same mode only reads. So a scope goes **around a region of many
operations**, a loop for example, not around each operation: a scope that changes the mode writes
the register on entry and again on exit, and every scope nested in it of the same mode only reads
it. The functions on arrays each hold a scope of their own, which sets the register only, not the
C library's mode; a program that calls them on short arrays in a loop holds one `Scope` around the
loop, so that theirs only read.

What a scope costs, measured on the shipped header
([Benchmarks](../developer/results/bench-upward.md#5-the-scopes)), entry and exit together: a
`Scope` that writes the mode took 21 to 23 ns on an Apple M3, and about 50 ns on an x86-64 machine
(a Zen 2 with glibc), where it also sets the C library's mode (122 ns in one program, where the code
of the call lay elsewhere); the scope of a function on arrays, which writes the register only, took
about 19 ns there. A nested scope of the same mode took under 1 ns on the M3; on the Zen 2 12 to 14
ns, and about 5 ns for the one that writes the register only.
So a scope goes around a region of many operations, not around each one.

### A NearestScope inside a Scope

A `NearestScope` inside a `Scope` is how a program calls the default types, or other code that
assumes rounding to nearest, in an upward region; a `Scope` inside a `NearestScope` works the same
way. Values cross the boundaries as [above](#code-next-to-a-scopes-boundary):

```cpp
--8<-- "docs/examples/cpp/concepts_upward.cpp:nearest"
```

```text
--8<-- "docs/examples/cpp/concepts_upward.txt:6:7"
```

## The functions on arrays

`kairn::upward::add`, `sub`, `mul` and `neg`, and `add` and `mul` with one number `t` for every
element, compute $z = x + y$, $x - y$, $x y$, $-x$, $x + t$ and $x t$ element by element, on views
of two plain arrays: `View<T>(upper, nlower, n)` holds the upper bounds and the negated lower
bounds of $n$ intervals, element $i$ the state $(u_i, n_i)$, and owns nothing; the view written is a
`View<T>`, the views read are `View<const T>`, to which a `View<T>` converts. Each element is the
set the operator of `Interval<T>` gives on it (the bits of the NaNs of an empty set may differ).

```cpp
--8<-- "docs/examples/cpp/concepts_upward.cpp:arrays"
```

```text
--8<-- "docs/examples/cpp/concepts_upward.txt:9:12"
```

- **Each holds its own scope** for the call (upward, the register only), so a program may call it
  where the mode is to nearest; it loads after the scope is set and stores before it ends. Inside a
  `kairn::upward::Scope` that scope costs one read. Called where the mode is to nearest, the
  scope was about 10% of a call or less from 256 elements of `double` on the Zen 2, and under 10% on
  the M3 from about 256 elements for a product and about 1024 for a sum
  ([Benchmarks](../developer/results/bench-upward.md#4-the-scope-of-a-function-on-arrays-by-length));
  below that, hold one `Scope` around the loop of calls.
- **The views have the same length**; for each view read, the view written has the same two
  arrays (in place, as `add(zs, zs, 1.0)` above) or arrays that overlap neither of them, and the two
  arrays it writes do not overlap each other. Every element read is a canonical state. A checked
  build checks all three; a view of another length is reported, and where the report returns the
  shortest length is used.
- **They are called by their qualified names**, `kairn::upward::add(z, x, y)`: they have internal
  linkage, in an unnamed namespace, which argument-dependent lookup does not search.
- Each runs the array form of its kernel: AVX2 where the file is compiled for it, NEON on AArch64,
  and elsewhere, or where the two-number form is forced, the kernel of one interval element by
  element ([The printers](../developer/design/upward.md#the-printers)).

An array of pairs, $(u, n)$ interleaved, has no function of its own: a loop of the interval type over
it, with `from_limbs` and `to_limbs` inside one `Scope`, is the same code
([Arrays](../developer/design/upward.md#arrays)).

## Differences from the default interval

1. **The sign of a zero bound** is unspecified, by the owner's decision of 2026-11-25. It can differ
   from the default type's, and between x86-64 and arm64, whose maximum instructions order $-0$ and
   $+0$ differently; the values are the same.
2. **Products are exactly rounded**: each bound is the rounding of the bound of the exact range. The
   default product of one limb may be one number of `T` wider when a product of bounds is nonzero
   and below $2^{2p-1}\eta$; this one is not. Every special case is answered as the default type
   answers it: the empty set, unbounded intervals, overflow, and $0 \cdot \infty = 0$.
3. **Operations with a number of `T`**: $x + t$, $t + x$, $x - t$, $t - x$, $x \cdot t$ and
   $t \cdot x$, and their compound forms `x += t`, `x -= t`, `x *= t`, with the values of the
   default $x \circ$ `Interval(t)`; an infinite $t$ or a NaN is the whole line. $x - t$ and $t - x$
   are compositions of proved kernels through an exact negation
   ([What is not machine-checked](correctness.md#what-is-not-machine-checked)).
4. **Nothing is `constexpr`**: constant evaluation rounds to nearest, so an operation that rounds
   would give another, wrong bound at compile time. A constant interval is made with the default
   type and converted.
5. **No midpoint, radius, `mid_rad`, `split`, `Ball` or bounds of two limbs** ([What it is
   for](#what-it-is-for)); no comparison operators, as for the default type (the three-valued
   `less`, `less_equal`, `greater`, `greater_equal`, `equal` and `not_equal`, and the relations of
   `kairn::upward::ieee1788`, as the default type has them).
6. **The operations that round run only inside an upward scope**, and so do the five integer
   roundings, which are exact but compute with sums that are exact only under the mode upward
   ([The functions of an interval](#the-functions-of-an-interval)). The other exact ones (the
   negation, the hull, the intersection, `abs`, `min`, `max`, the magnitude and the mignitude, the
   predicates, the comparisons, the relations, the conversions, the constructors) give the same
   result in every rounding mode.
7. **Storage and accessors.** `from_limbs` and `to_limbs` read and write $(u, n)$, where the default
   type's `from_limbs` reads the limbs of the bounds, the lower first; `lower()` and `upper()`
   return the default type's convention, $+\infty$ and $-\infty$ for the empty set.
8. **No implicit conversion** between the two interval types, in either direction, and no operation
   that mixes them.

The statements of its kernels, in the IEEE model only, and the status of each are on their reference
pages ([The round-up interval: its kernels](../reference/upward.md)). As for the default types, an
operation compiles without the marker `kairn::unverified` only when its kernel is proved
([Unverified](correctness.md#unverified)); with the marker on an operand it compiles in every
state: `kairn::unverified(x) + y`, `x.hull(kairn::unverified(y))`, and, for the members without an
operand, on the marked interval itself, `kairn::unverified(x).is_empty()`; a function on arrays on a
marked first input, `kairn::upward::add(z, kairn::unverified(x), y)`. In this version every kernel
of the one-limb round-up interval is proved, so no operation of it needs the marker (for two limbs,
[Two limbs](#two-limbs)).

## The functions of an interval

The operations of the owner's list of 2026-12-14 that the one-limb round-up interval has, each one
proved kernel with the meaning IEEE 1788 gives it, the empty set and unbounded intervals included
([The exact operations of stage S1](../developer/design/upward.md#the-exact-operations-of-stage-s1)):

| Operation | What it is | Rounding |
|---|---|---|
| `abs(x)`, `min(x, y)`, `max(x, y)` | the hull of the image: $[\mathrm{mig}\,x, \mathrm{mag}\,x]$, $[\min(a, c), \min(b, d)]$, $[\max(a, c), \max(b, d)]$ | exact, every mode |
| `floor(x)`, `ceil(x)`, `trunc(x)`, `round(x)`, `roundeven(x)` | the bounds rounded to integers: $[\lfloor a\rfloor, \lfloor b\rfloor]$ and so on, `round` with ties away from zero (C `round`), `roundeven` with ties to even (C23 `roundeven`) | exact, inside a scope |
| `sqr(x)` | $\{x^2 : x \in X\}$, tighter than `x * x` where $0$ is inside | rounded outward, inside a scope |
| `width(x)` | $b - a$ rounded up; NaN for the empty set | rounded up, inside a scope |
| `x.magnitude()`, `x.mignitude()` | $\max(\lvert a\rvert, \lvert b\rvert)$; $0$ when $0 \in X$, otherwise $\min(\lvert a\rvert, \lvert b\rvert)$; NaN for the empty set | exact, every mode |
| `x.is_singleton()`, `x.is_common()` | one member; nonempty and bounded (the answer of `is_finite()`) | exact, every mode |
| `ieee1788::less`, `strictLess`, `precedes`, `strictPrecedes` | the order relations of IEEE 1788, under the names of `kairn::ieee1788` | exact, every mode |
| `x / y`, `x / t`, `t / x`, `x /= y`, `x /= t`, `recip(y)`, `sqrt(x)` (stage S3) | the quotient over the divisor's members other than 0 and the root over the radicand's members at least 0, as IEEE 1788 says and `Interval<T, 1>` computes them (`X / [0, 0]` and the root of a negative interval empty, a divisor around 0 the whole line or a half-line) | rounded outward, inside a scope: the bounds of `Interval<T, 1>` |

`min` and `max` are declared `(min)` and `(max)`, so that a macro `min` or `max` (`<windows.h>`)
does not expand in them; call them qualified, `kairn::upward::min(x, y)`, or as `(min)(x, y)` where
such a macro is defined. The five integer roundings compute each bound with two sums that are exact
under the mode upward only (the ceiling by the addition and subtraction of $2^{p-1}$): like the
operations that round they are of internal linkage and run inside a `Scope`, and a checked build
reports one called outside. The two- and four-limb intervals have `sqr` and `width` (and `radius`)
of their own, and, since stage S1, `abs`, `min`, `max`, `ieee1788::less`, `ieee1788::strictLess` and
`is_common()`, each a kernel of their own; none has the others. That of any number of limbs has
`sqr` and `width` only ([Two limbs](#two-limbs), [Four limbs](#four-limbs),
[Any number of limbs](#any-number-of-limbs)).

**The division and the root** have no kernel of their own (the owner's decision of 2026-12-17,
"Straightforward, then measure"). Each converts its operands to `Interval<T, 1>` (exact), computes
the default type's quotient or root (kernels `interval_div_1` and `interval_sqrt_1`) to nearest
inside a scope of its own that sets the control register's mode to nearest, and converts the result
back (exact), the values crossing the scope's boundaries through barriers: the bounds of the default
type (the sign of a zero bound aside), one theorem for each operation (`proofs/theories/IeeeComposed.v`). A number `t`
is `Interval(t)` of the default type, so a NaN or an infinite `t` is the whole line. The two writes
of the control register cost more than the quotient: the quotient 14 to 16 times the type's
product on the Linux machine, about 33 times on the Mac
([the benchmarks](../developer/results/bench-enclosure-divsqrt.md)). On MSVC the
scope has the gap of every scope ([MSVC](#msvc)).

## Checks

In a build with `KAIRN_CHECKS` (1 by default without `NDEBUG`), the header asserts what it needs and
reports through `KAIRN_ENVIRONMENT_FAILURE`, as the default types report the environment
([When the environment is wrong](environment.md#when-the-environment-is-wrong)): by default the
reason is printed and the program stopped, and a program may define the macro to a statement of its
own. By the owner's decision of 2026-11-24 the checks that are not strictly needed are assertions,
made in a checked build only:

- before each operation that rounds: the mode is upward, and flush to zero and denormals-are-zero
  are off (one read of the register; on a target with neither register, the C library's mode);
- before each exact operation: flush to zero and denormals-are-zero are off, under which a
  comparison reads a subnormal number as zero;
- after either, the interval operands are canonical, and so are what `from_limbs` is given and the
  default interval that the conversion is given; when the check of the environment reported and
  `KAIRN_ENVIRONMENT_FAILURE` returned, the operands are not checked;
- in a function on arrays, inside its scope: the lengths of the views, the arrays that overlap, and
  that every element read is canonical;
- on entry of an upward scope that writes the mode: that the file's build honors it, by computing
  $1 + 2^{-60} > 1$ on literal operands in a function of its own, which a build that computes it at
  compile time, to nearest, makes false.

Unlike the default types, whose operands that are not canonical stop the program, every report of
this header goes through `KAIRN_ENVIRONMENT_FAILURE`, that of an operand included. A release build
makes none of these checks. What a scope does, and the special cases of the kernels, are the same
in both. The default `kairn::self_test()` fails inside an upward scope, as it should: it checks the
environment of the default types.

## The self-check

```cpp
--8<-- "docs/examples/cpp/concepts_upward.cpp:self_test"
```

```text
--8<-- "docs/examples/cpp/concepts_upward.txt:1:1"
```

`kairn::upward::self_test()` returns a `kairn::Status`, as `kairn::self_test()` does: `ok()` and
`message()`, `failure` the first probe that failed and `kernel` its case (a kernel and limb type with
its operands, or the scope that failed), and `limitation`, with `limited()`, its advice. It holds its
own scopes, a `NearestScope` around it all, and restores the caller's state, so it may be called
inside a `Scope`. It has internal linkage, so it tests the file that calls it, with that file's
options; a program calls it from each file built with other options. It fails, in this order:

1. when the mode does not read back as upward with flush to zero off inside a `Scope` or the scope
   of the functions on arrays, when the C library's mode does not follow a `Scope`, when the
   hardware does not round upward inside them ($1 + 2^{-60}$ through the header's sum), and when a
   scope does not restore the caller's mode and flush to zero;
2. when results below the normal range are flushed to zero, subnormal operands read as zero, or a
   tiny positive product not rounded up to the smallest subnormal number, inside a scope;
3. when a kernel, for `double` and `float`, gives another result than the generator's exact
   interpreter on fixed operands read through `volatile` objects, and again written as literals,
   which a build that computes them while it compiles, to nearest, shows;
4. when a negation was moved through a product (the product's negated lower bound);
5. when a special case differs from the default `Interval<T, 1>`: unbounded operands, overflow,
   $0 \cdot \infty$, $[0, 0]$ times the whole line, the empty set, a number that is not finite;
6. when an operation was merged with one before its scope, moved above the scope's change of mode,
   or **moved below its end**, its result being used only after the scope, each in several shapes;
7. when a function on arrays differs from the operators of `Interval<T>` on a short array.

It gives advice in `limitation`, without failing, when the file's own arithmetic ignores the mode
(a sum of literals, $(-a)\,b$, or $a + b$ against $-((-a) - b)$, of the file's own code, computed
as if to nearest), when a product
of the file's own code was contracted with a sum into one fused multiply-add, and when a
computation of a default type right after an upward scope, on operands in registers, came out as if
computed inside it. The first two do not make the header's results wrong; the third is about the
default types, which are the program's to place
([The self-check](../developer/design/upward.md#the-self-check)). Which advice a build gets depends
on the compiler and its options: a build that contracts the file's own `a * b + c` gets the
second.

**Its limits.** It tests its own copies of the operations, compiled in the file that calls it, not
every place where the program uses them; a compiler can move code in a program where it did not in
the self-check's own shapes; and on MSVC it probes the gap below in its own shapes only. It is
evidence, not proof: with the barriers it is a second line of defence, not the first.

## MSVC

MSVC is supported, with a barrier per scope, by the owner's decision of 2026-11-25, and **its
assurance is weaker than on GCC and Clang**. MSVC has no inline assembly on x64, so the barrier that
orders the operations on GCC and Clang does not exist there. Instead each scope, after writing the
register (or reading it, when nothing changes), reads a zero from a `volatile` object into a
per-thread variable of the header, and every kernel that rounds ORs that zero into its first input,
on which every one of its rounded operations depends; the scopes write MXCSR through a function that
is never inlined. An operation therefore depends on a read made after the mode was set: it cannot be
computed at compile time, merged with one before the scope, or moved above the scope.

**The gap.** Nothing forces MSVC to compute an operation before the scope ends rather than after the
scope's restoring write, under the mode the scope restores. It was not observed in the investigation
that preceded the decision, and the self-check and the tests look for exactly that movement; but on
MSVC no barrier of the header prevents it, where on GCC and Clang the barrier on each result does.

Also on MSVC: `/fp:strict` is required and `/fp:contract` refused, both by the guard
([below](#the-compile-time-guard)). The per-thread zero is one object in all the files of a module:
the test `api.upward.units` checks it with a scope in one file and the operation in another, linked
as they are and, where CMake supports it, with whole-program optimization. Each module of Windows, a
program or a DLL, has its own copy of it, which the scopes of another module never write. Of two
modules one arrangement is tested, by `api.upward.dll`: a scope of the program around calls of a
function that a DLL exports and that runs the header's operations (a product of
`kairn::upward::Interval<double>`, a sum, a product by a number and a function on arrays). The
probes of `api.upward.units` passed there at `/Od`, `/O2` and `/O2 /GL`. They pass because the call
into the DLL is opaque to the compiler, not through the barrier per scope: the DLL's operations
read the DLL's own copy of the zero, which no scope of the program refreshes. So **keep a scope and
the operations it holds in one module**: that is the arrangement the barrier per scope protects
(a function of a DLL that holds its own scope is such a case, and is tested too). The arrangement
across two modules is tested as described, and not promised beyond that test.

## Contraction

`-ffp-contract=off` is not required. No listing has a product that feeds a sum (the products feed
maxima), the inputs of every kernel pass through barriers on GCC and Clang, so that nothing of the
program can be fused into a kernel, and `/fp:strict` excludes contraction on MSVC. The program's own
arithmetic inside a scope may be contracted, which is the program's business; the self-check reports
it as advice ([Contraction](../developer/design/upward.md#contraction)).

## The compile-time guard

Unless the program defines `KAIRN_UPWARD_OPTIONS_UNCHECKED` before including it, the header stops the
build where the compiler shows that the options are missing:

| Compiler | The header stops the build when |
|---|---|
| GCC | `__ROUNDING_MATH__` is not defined (no `-frounding-math`) |
| MSVC (not clang-cl) | `_M_FP_STRICT` is not defined, or `_M_FP_CONTRACT` is |
| Clang, Apple clang, clang-cl | never: they define no macro for `-frounding-math` or for contraction |
| any | `config.hpp`'s refusals (fast-math, finite-math-only, reassociation, ...), which the macro does not override |

The message names the option and the target `kairn::upward`:
`kairn/upward.hpp needs -frounding-math with GCC (the CMake target kairn::upward adds it)`,
`kairn/upward.hpp needs /fp:strict with MSVC`, and
`kairn/upward.hpp does not work with /fp:contract: compile with /fp:strict`, each followed by what
the option does and how to take the options on oneself. `KAIRN_UPWARD_OPTIONS_UNCHECKED` says that
the program takes the options on itself, for a compiler the header does not know or an option set by
a pragma it cannot see; it turns off the rows of GCC and MSVC and nothing else. Where the header
cannot see a missing option (Clang always, the others with the macro), an upward scope that writes
the mode reports, in a checked build, a file whose build ignores the mode, and the self-check
reports it as advice. Without the options the header's own operations are still right on GCC and
Clang, through their barriers, and they were right in the tests with MSVC under `/fp:precise` too,
through the barrier per scope; `/fp:strict` stays required with MSVC, and the program's own
arithmetic inside a scope is right on no compiler without the options.

## The CMake target

`kairn::upward` links `kairn::kairn` and adds the option to the files of the targets that link it:
`-frounding-math` for GCC and Clang, `/clang:-frounding-math` for clang-cl, `/fp:strict` for MSVC.
It adds nothing else: on x86-64 the headers that `kairn/upward.hpp` includes, those of the default
interval, compile only for a processor with fused multiply-add, which a target gets from
`kairn::fma` or its own flags ([Hardware FMA](../getting-started/index.md#hardware-fma)).
`kairn::kairn` itself never gains the option. Kairn added with `add_subdirectory`, and
`find_package(kairn)` in a project that has enabled C++, both define the target; the consumer
checks build a program with it so:

```cmake
--8<-- "tests/consume/add_subdirectory/CMakeLists.txt:6:7"
```

## Two limbs

`kairn/upward2.hpp`, which includes `kairn/upward.hpp` and which no other header includes, adds the
round-up interval of two limbs, `kairn::upward::Interval<T, 2>` with `T` `float` or `double`, and
its functions on arrays on views `kairn::upward::View<T, 2>`: each bound a sum of two `T`s (about 106
bits with `double`, 48 with `float`), computed under the rounding mode upward with the same scopes,
options, checks and rules as one limb (every section above holds of it, but where this one says
otherwise). It is an opt-in alternative to the default `kairn::Interval<T, 2>`, used only for speed,
and it is generated as the rest of the library is: every operation runs one kernel of
`include/kairn/gen/upward2.hpp`, printed from the listings `gen/kernels/upward_*_2.kernel` for both
formats, and no arithmetic is written by hand. What follows names `double`; with `float` read
`float` for it, binary32 for binary64, and the constants of binary32 (since version 0.8.0).

```cpp
--8<-- "docs/examples/cpp/concepts_upward2.cpp:include"
```

**The names.** The one-limb type is now `Interval<T, K = 1>`, and its views `View<T, K = 1>`, so that
`Interval<double>` means what it did and code that names it compiles unchanged;
`Interval<double, 2>` and `View<double, 2>` are declared by `kairn/upward2.hpp`, and naming them
without it fails to compile with a message that says to include it. A program's forward declaration
`template <class T> class Interval;` in `kairn::upward`, or a use of the class as a template template
argument of one parameter, no longer compiles, and the mangled names have changed (the library is
headers only: a rebuild is enough). `float` and `double`, as for one limb: `Interval<float, 2>`
since version 0.8.0, with the same interface and the same statements; no operation mixes the two
types, and no conversion between them exists.

**Storage.** The interval $[a, b]$ is two *upper pairs*, $(u_h, u_l)$ of value $b$ and $(n_h, n_l)$
of value $-a$, each *upper-normalized*: $h = \mathrm{RU}(h + l)$, so that $l \le 0$ and $h$ alone is
the tightest `double` above the bound. In registers the heads $(u_h, n_h)$ and the second limbs
$(u_l, n_l)$, lane 0 the upper bound, as one limb holds $(u, n)$; in memory, and in `from_limbs` and
`to_limbs`, $u_h, n_h, u_l, n_l$. The canonical states: the empty set (the heads quiet NaNs, the
second limbs NaNs or zeros); a nonempty interval, each pair upper-normalized with finite limbs, or
$(+\infty, 0)$ for an unbounded side, a head $\pm\Omega$ with a second limb zero, and $a \le b$. Every
operation returns a canonical state and requires canonical operands (checked in a checked build).

**What it has**, with the names of the one-limb type:

- the constructors from one `double` or two (and `from_bounds`), with the cases of one limb (the
  empty set when `hi < lo`, the whole line for a NaN or the same infinity twice), `empty()`,
  `whole()`, `from_limbs` and `to_limbs`;
- the exact members: `lower()` and `upper()` (the heads, the bounds rounded outward to `double`s;
  $+\infty$ and $-\infty$ for the empty set), `is_empty()`, `is_finite()`, and the predicates of a
  filter, `certainly_positive()`, `certainly_negative()` and `contains_zero()`;
- `+`, `-` and `*` of two intervals and with a `double` on either side, unary `-`, `+=`, `-=` and
  `*=`, `kairn::upward::sqr(x)` (tighter than `x * x` where `x` contains zero), and
  `kairn::upward::width(x)` and `radius(x)`, rounded up;
- the exact operations of stage S1 ([The functions of an interval](#the-functions-of-an-interval)):
  `kairn::upward::abs(x)`, `(min)(x, y)` and `(max)(x, y)`, the relations
  `kairn::upward::ieee1788::less(x, y)` and `strictLess(x, y)`, and `x.is_common()` (the answer of
  `is_finite()`, from a kernel). Each is one kernel that compares the bounds of two limbs as pairs,
  the heads first and the second limbs on a tie, and copies whole bounds: no limb is computed, so
  the result is exact, the same in every mode, and needs no scope;
- the conversions, none implicit: `Interval<double, 2>(x)` of a one-limb `x` and `Interval<double>(y)`
  of a two-limb `y` (the narrowest one-limb interval that contains it), both exact, in any mode;
  `kairn::upward::from_interval(d)` of a default `kairn::Interval<double, 2>`, under the mode upward
  (a bound whose second limb is not a number of the format is rounded outward), and
  `kairn::upward::to_interval(y)` to it, under rounding to nearest, the same bounds;
- the functions on arrays `kairn::upward::add`, `sub` and `mul` on views of four plain arrays,
  `View<double, 2>(upper_heads, upper_tails, nlower_heads, nlower_tails, n)`, with the rules of one
  limb ([above](#the-functions-on-arrays)): each holds its own scope, the views have the same length,
  the result goes into an operand's arrays or arrays that overlap neither, and they are called by
  their qualified names. The sum and the difference give each element the operator's set. The
  product has a kernel of its own, `upward_mul_sel2_2`, which chooses its candidates by selects where
  the operator's `upward_mul_2` branches: the same statement, but its result may differ from the
  operator's in the last bits. Near overflow (a leading product or a candidate's head not below
  the largest finite `double` in magnitude) an element takes the operator's `upward_mul_2`, and
  its result is the operator's.

```cpp
--8<-- "docs/examples/cpp/concepts_upward2.cpp:sign"
```

```cpp
--8<-- "docs/examples/cpp/concepts_upward2.cpp:sign_call"
```

```text
--8<-- "docs/examples/cpp/concepts_upward2.txt:2:3"
```

```cpp
--8<-- "docs/examples/cpp/concepts_upward2.cpp:convert"
```

```text
--8<-- "docs/examples/cpp/concepts_upward2.txt:4:6"
```

```cpp
--8<-- "docs/examples/cpp/concepts_upward2.cpp:arrays"
```

```text
--8<-- "docs/examples/cpp/concepts_upward2.txt:7:8"
```

The program is
[`docs/examples/cpp/concepts_upward2.cpp`](https://github.com/danielepanozzo/kairn/blob/main/docs/examples/cpp/concepts_upward2.cpp),
which ctest builds with `kairn::upward` and `kairn::fma` under each contraction setting and whose
output it compares with the text above (`api.example.concepts_upward2`).

**What is guaranteed.** Each kernel has a statement in the model of IEEE 754 with its operations
rounded upward (`gen/claims_upward2.json`; the design page's
[Statements](../developer/design/upward-multi.md#statements)). Those of the arithmetic say that the
result is canonical, empty exactly when an operand is, and contains every value of the operation on members of the operands
($0 \cdot \infty = 0$, the members being real numbers); and for bounded operands whose exact range is
within half the overflow threshold, the result is bounded and each of its bounds is outside the exact
one by at most $A|v| + B$, $v$ that bound, $u = 2^{-53}$ and $\eta = 2^{-1074}$ with `double`,
$u = 2^{-24}$ and $\eta = 2^{-149}$ with `float`:

| Operations | $A$ | $B$ |
|---|---|---|
| sum, difference, with a `double` or not, and on arrays | $64 u^2$ | $16\eta$ |
| product, square, product by a `double`, and the product on arrays | $40 u^2$ | $8\eta$ |
| the conversion from the default `Interval<double, 2>` | $4 u^2$ | $0$ |

`width` and `radius` give at least the width (half of it), and at most the width $W$ plus
$64 u^2 W + 16\eta$, rounded up (half of that, rounded up), for $W$ within half the overflow
threshold. These are not the tightest constants: the one-limb type is exactly rounded, this one is
not. Near $\Omega$ a bound may become infinite where the exact one is finite; a bound beyond $\Omega$
is infinite, and a head $\pm\Omega$ has a second limb zero. Where a product's leading products are
not finite and below $\Omega$ in magnitude (an operand empty or unbounded, $0 \cdot \infty$, an
overflow), it is the one-limb product of the heads, as wide as one limb's. The special cases otherwise
follow `Interval<double, 2>`: the empty set, unbounded intervals, and the whole line for an infinite
or NaN number operand. The sign of a zero bound is unspecified, as for one limb.

**Which statements are proved** is on the [proofs page](../proofs/index.md). As for one limb, an
operation compiles without the marker `kairn::unverified` only when its kernel is proved, and with
the marker on an operand in every state (`kairn::unverified(x) * y`,
`kairn::upward::sqr(kairn::unverified(x))`, `kairn::upward::mul(z, kairn::unverified(xs), ys)`). In
this version all 27 kernels of two limbs are proved, so no operation of the type needs the marker;
the example above marks its products all the same, so that it does not depend on the statuses.
What is not machine-checked is what it is for one limb ([above](#what-the-program-guarantees)):
that the operations that round run as IEEE 754's rounded upward, which the options and the scopes
arrange; `x - t` and `t - x`, compositions through an exact negation; `is_finite()`, a test of bits;
the functions on arrays as loops of their kernels.

**Division and square root** (`x / y`, `x / t`, `t / x`, `/=`, `recip`, `sqrt`) go through
`Interval<T, 2>` as those of one limb go through `Interval<T, 1>` ([above](#the-functions-of-an-interval)):
the conversion in rounds to nearest inside the scope, the quotient or root of `Interval<T, 2>`
(`interval_div_2`, `interval_sqrt_2`: the two-limb quotient or root widened by its proved error),
and the conversion out after the scope, upward, which moves each bound out by at most $4u^2$ of it;
one theorem for each (`proofs/theories/IeeeComposed.v`).

**What it does not have**, because no kernel of two limbs computes it: the
hull and the intersection, membership and inclusion (`contains`, `member`, the relations of
`kairn::upward::ieee1788` but `less` and `strictLess`), the comparisons (`<` and the others), `is_whole()` and
`certainly_zero()`, the conversion to the default type as a member (`x.to_interval()`; the function
`kairn::upward::to_interval(x)` is there), and the functions on arrays of a negation or with a
number; nor, as for one limb, a midpoint, `split`, a `Ball`, or anything `constexpr`. Each fails to
compile with a message that says so, as `x.contains(t)` does; the tests compile each
(`api.upward2.reject.*`). Of the
functions of stage S1 ([The functions of an interval](#the-functions-of-an-interval)), the type
does not have the integer roundings (`floor`, `ceil`, `trunc`, `round`, `roundeven`),
`magnitude()` and `mignitude()`, `is_singleton()`, and `ieee1788::precedes` and `strictPrecedes`:
each needs the exact sign or value of a sum of limbs of the two bounds, or a result type, that no
kernel of two limbs states yet
([What stage S1 leaves out](../developer/design/upward-multi.md#what-stage-s1-leaves-out)), and each
fails to compile with a message that says so (`api.upward2.reject.no_is_singleton` and the others).

**Where it compiles.** GCC and Clang, on x86-64 with fused multiply-add and on AArch64, which the
tests run on Linux x86-64 and arm64 (GCC and Clang) and macOS arm64 (Apple clang): on x86-64 the
generated header refuses a build without FMA (`-mfma`, which `kairn::fma` adds, or a `-march` that
has it); with AVX2 the functions on arrays take four elements at a time; on AArch64 NEON. On another
target, or where `KAIRN_UPWARD_FORM=KAIRN_UPWARD_FORM_NUMBERS` forces it, the form of two numbers is
used, with a correctly rounded `std::fma`. **MSVC is refused** by an `#error` of the header: the
barriers of its kernels are those of GCC and Clang. clang-cl is not refused but has never been
tested, and the tests of two limbs are not registered with it; no Windows build of two limbs is
tested.

**The self-check.** In a file that includes `kairn/upward2.hpp` before the call,
`kairn::upward::self_test()` also checks the kernels of two limbs: each against the generator's
interpreter on fixed operands, read through volatile objects and written as literals; an operation
merged with one before its scope, or moved below its end; each function on arrays against its kernel
element by element.

```cpp
--8<-- "docs/examples/cpp/concepts_upward2.cpp:self_test"
```

**What it costs**, measured on version 0.6.0 on an Apple M3 Max and an AMD EPYC 7452
([the measurements](../developer/results/bench-upward.md#two-limbs)): in loops a sum takes 2.1 to
5.6 ns and a product 1.7 to 3.3 ns, 0.21 to 0.35 and 0.04 to 0.07 of the time of the default
`Interval<double, 2>`; a 3 by 3 determinant on points 0.10 to 0.14 of its time, about the time of
`Ball<double, 2>`; 3.8 to 9.4 times the one-limb type's time for a sum, under twice for a product.
The product on arrays, which does not branch on signs, takes 1.2 to 2.2 times a loop of the
operator's product on operands whose signs repeat. With `float` (version 0.8.0,
[the measurements](../developer/results/bench-upward.md#float-limbs)) an operation takes about the
time it takes with `double` (0.73 to 1.10; a chain of products whose values fall in binary32's
subnormal range 1.21 to 1.25 on the AMD EPYC), and the functions on arrays about half (0.48 to 0.54).

**What is tested**, in the quick tier with the label `upward`: the exact checks of every operation
and function on arrays on random operands of eleven classes and on every pair of a list of special
values, in exact integer arithmetic (`api.upward2.check`, in each form of the registers and in a
checked build; on a million cases per class in the full tier); the self-check in each form; a scope in
one file and the operations in another; the reports of a checked build; what must not compile; the
compiled kernels against the generator's interpreter, bit for bit, alone and composed
(`crosscheck.compiled.upward2`); the instructions of the compiled kernels (`objcode.upward2`); and a
consumer project, through `add_subdirectory` and through `find_package`
([Testing](../developer/testing.md#two-limbs)).

## Four limbs

`kairn/upward4.hpp`, which includes `kairn/upward2.hpp` and through it `kairn/upward.hpp`, and which
no other header includes, adds the round-up interval of four limbs, `kairn::upward::Interval<T,
4>` with `T` `float` or `double`, and its functions on arrays on views `kairn::upward::View<T, 4>`:
each bound a sum of four `T`s (about 212 bits with `double`, 96 with `float`), computed under the rounding mode upward with the same scopes, options,
checks and rules as one limb (every section above holds of it, but where this one says otherwise).
The default types have no interval of four limbs yet (they are Milestone 4's); this one is used for
speed, as the others are, and for the bits that two limbs do not hold. It is generated as the rest of
the library is: every operation runs one kernel of `include/kairn/gen/upward4.hpp`, printed from the
listings `gen/kernels/upward_*_4.kernel`, which `gen/kairn_gen/upward_k.py` writes from networks
defined once for every number of limbs ([the design page](../developer/design/upward-k.md)); no
arithmetic is written by hand. It replaces the experimental four-limb header of versions 0.5.0 and
0.6.0, removed in 0.7.0 with no alias ([The removed experimental headers](experimental.md#the-removed-experimental-headers)
says how a program moves).

```cpp
--8<-- "docs/examples/cpp/concepts_upward4.cpp:include"
```

**The names.** `Interval<T, 4>` and `View<T, 4>`, `T` `float` or `double`, are declared by
`kairn/upward4.hpp`; naming them without it fails to compile with a message that says to include
it. `Interval<float, 4>` since version 0.8.0, with the same interface and statements as
`Interval<double, 4>`; no operation mixes the two types. What follows names `double`; with `float`
read `float` for it and binary32 for binary64.

**Storage.** The interval $[a, b]$ is two *upper expansions* of four limbs, $(u_0, u_1, u_2, u_3)$
of value $b$ and $(n_0, n_1, n_2, n_3)$ of value $-a$, each upper-normalized pair by pair, $z_i =
\mathrm{RU}(z_i + z_{i+1})$: each later limb is at most zero and smaller in magnitude than the gap
below the limb before it, and the head alone is the tightest `double` above the bound. In registers
$R_i = (u_i, n_i)$, lane 0 the upper bound, as one limb holds $(u, n)$; in memory, and in
`from_limbs` and `to_limbs`, $u_0, n_0, u_1, n_1, u_2, n_2, u_3, n_3$. The canonical states: the
empty set (the heads quiet NaNs, the later limbs NaNs or zeros); a nonempty interval, each expansion
upper-normalized with finite limbs, or $(+\infty, 0, 0, 0)$ for an unbounded side, a head $\pm\Omega$
with later limbs zero, and $a \le b$. Every operation returns a canonical state and requires canonical
operands (checked in a checked build).

**What it has**, with the names of the types of one and two limbs:

- the constructors from one `double` or two (and `from_bounds`), with the cases of one limb,
  `empty()`, `whole()`, `from_limbs` and `to_limbs`;
- the exact members `lower()` and `upper()` (the heads), `is_empty()`, `is_finite()`,
  `certainly_positive()`, `certainly_negative()` and `contains_zero()`;
- `+`, `-` and `*` of two intervals and with a `double` on either side, unary `-`, `+=`, `-=` and
  `*=`, `kairn::upward::sqr(x)` (tighter than `x * x` where `x` contains zero), and
  `kairn::upward::width(x)` and `radius(x)`, rounded up;
- the exact operations of stage S1, as two limbs: `kairn::upward::abs(x)`, `(min)(x, y)`,
  `(max)(x, y)`, `kairn::upward::ieee1788::less(x, y)` and `strictLess(x, y)`, and `x.is_common()`;
  each compares bounds of four limbs limb by limb, the first difference deciding, and copies whole
  bounds: exact, in every mode, with no scope;
- the conversions, none implicit: `Interval<double, 4>(x)` of a one-limb or two-limb `x`, and
  `Interval<double>(y)` and `Interval<double, 2>(y)` of a four-limb `y` (its first limbs: the
  narrowest interval of fewer limbs that contains it), all exact, in any mode;
  `kairn::upward::from_interval<4>(d)` of a default `kairn::Interval<double, 2>`, under the mode upward
  (each bound peeled into four limbs, each rounded outward); and `kairn::upward::to_interval(y)` to
  it, under rounding to nearest (the bounds of `y`'s first two limbs);
- the functions on arrays `kairn::upward::add`, `sub` and `mul` on views of eight plain arrays,
  `View<double, 4>(u0, u1, u2, u3, n0, n1, n2, n3, n)`, with the rules of one limb
  ([above](#the-functions-on-arrays)). Each element's result is the operator's, bit for bit: the
  product on arrays has no kernel of its own, and runs the operator's product kernel element by
  element.

```cpp
--8<-- "docs/examples/cpp/concepts_upward4.cpp:sign"
```

```cpp
--8<-- "docs/examples/cpp/concepts_upward4.cpp:sign_call"
```

```text
--8<-- "docs/examples/cpp/concepts_upward4.txt:2:3"
```

Two limbs hold about 106 bits: the cube of $a = 1 + 2^{-52}$ needs 157, so the two-limb result
contains $2^{-156}$ but also 0, and cannot give its sign; four limbs give it exactly.

```cpp
--8<-- "docs/examples/cpp/concepts_upward4.cpp:convert"
```

```text
--8<-- "docs/examples/cpp/concepts_upward4.txt:4:6"
```

```cpp
--8<-- "docs/examples/cpp/concepts_upward4.cpp:arrays"
```

```text
--8<-- "docs/examples/cpp/concepts_upward4.txt:7:8"
```

The program is
[`docs/examples/cpp/concepts_upward4.cpp`](https://github.com/danielepanozzo/kairn/blob/main/docs/examples/cpp/concepts_upward4.cpp),
which ctest builds with `kairn::upward` and `kairn::fma` under each contraction setting and whose
output it compares with the text above (`api.example.concepts_upward4`).

**What is guaranteed.** Each kernel has a statement in the model of IEEE 754 with its operations
rounded upward (`gen/claims_upward4.json`; the design page's
[Claims](../developer/design/upward-k.md#claims)), and **all 27 are proved** in that model, on all
values ([proofs page](../proofs/index.md)), so no operation needs the marker `kairn::unverified`.
Those of the arithmetic (the sum, the difference, the products, the square, the operations with a
`double`, the width and the radius) are the design page's stage 1, soundness: the result is
canonical, empty exactly when an operand is, and contains every value of the operation on members of
the operands ($0 \cdot \infty = 0$, the members being real numbers); a bound is finite only where the
exact one is within $\Omega$. **They do not say how close the result is to the exact one**: no width
bound is stated at four limbs, where two limbs states one (the design page's stage 2). Those of the
conversions do: to one and two limbs and the bounds, the narrowest result around the operand, the
negation exact, and from the default `Interval<T, 2>` each bound within $16u^4\lvert v\rvert$ of
the bound $v$ when both bounds are at most $2^{e_{\max}-1}$ in magnitude ($u = 2^{-53}$ with
`double`, $2^{-24}$ with `float`).

Its limits: `float` and `double` only, binary32 and binary64, for which the kernels are
generated; the product of two intervals and the square (`upward_mul_4`, `upward_sqr_4`) are proved
from precision 4, which binary32's 24 bits and binary64's 53 meet (the proofs' audit applies each
theorem to both formats), and the other kernels at every precision (at precision 1 the statements of
those two are false, and the generator's tests pin the cases); and what the proofs cannot see is what
it is for one limb ([above](#what-the-program-guarantees)): that the operations that round run as
IEEE 754's rounded upward, which the options and the scopes arrange; `is_finite()`, a test of bits;
the functions on arrays as loops of their kernels.

**How wide a sum is.** The removed experimental header computed a sum whose result cancelled more
than 48 bits of its operands exactly, on a cold path of integers; the type has no such path (a
fallback built only from operations that the proofs can express replaced it). Its sum's result
contains the exact one, proved. How far above it a bound can be is proved in the real model, for
every number of limbs and not yet carried to the IEEE statements of these kernels: each bound of the
sum exceeds the exact bound $v$ by at most $D_4(u^4\lvert v\rvert + u^5(\lvert x\rvert + \lvert
y\rvert))$, with $D_4 = 66176$ and $\lvert x\rvert$, $\lvert y\rvert$ the magnitudes of the operands'
bounds (`gadd_excess_mixed` in `UpwardKRealSumExcess.v`, under no hypothesis on underflow); it is the form
of the claim the sum is to state, the owner's decision 21 of the
[design page](../developer/design/upward-k.md#decisions). The
constant is not sharp: the probe's searches and exhaustive runs measured at most 6.53 in its place
(`experiments/upward-k/README.md`, section 14.4). What the bound says: four limbs relative to the
result when the operands do not cancel, and an error of about $u^5$ of the operands when they do, one
limb more than four limbs of the operands. Relative to the result alone no constant holds after a
cancellation of a whole limb: in binary64, $x$ = (`-0x1.000000000002fp-1`, `-0x1.66p-105`,
`-0x1.0000000000002p-162`, `-0x1.fffffffffffefp-216`) and $y$ = (`0x1.0000000000030p-1`,
`-0x1.ffffffffffffdp-54`, `-0x1.9ffffffffffffp-109`, `-0x1.ffffffffffffbp-163`) sum exactly to
$17 \cdot 2^{-268}$, and the upper bound of their sum is $24 \cdot 2^{-268}$, $7/17$ of the exact sum
above it, where the operands are near $1/2$ (`gen/tests/test_upward4.py` pins this family through
the listings). The same holds of `width` and `radius`, the head of the sum $x + (-x)$: on an interval
narrower than four limbs can tell from its bounds, the width is an upper bound, but it can be far
above the exact one relative to it (the exact checks print how many are; on intervals whose width is
$2^{-249}$ of their bounds, they found widths $2^{-17}$ above it).

**How wide a product is.** Its result contains the exact one, proved. How far above it a bound can
be is proved in the real model at four limbs (and at three), not yet carried to the IEEE statements
of these kernels, and only under a condition on the operands' limbs; it is the form of the claim the
product is to state, the owner's decisions 23 and 24 of the
[design page](../developer/design/upward-k.md#decisions). For operands $(a_0, a_1, a_2, a_3)$ and
$(b_0, b_1, b_2, b_3)$ of one lane whose heads' product is at least $2^{-814}$ in magnitude, and
with, when both second limbs are nonzero and their product is positive, $\lvert a_0b_1\rvert +
\lvert a_1b_0\rvert \ge 64\eta$ ($\eta = 2^{-1074}$), the bound exceeds the exact bound $v$ by at most
$10752u^4\lvert v\rvert$, at every size of $v$ and with no term in $\eta$ (`mul4_limbs` in
`UpwardKRealMulExcessLimbs.v`, from precision 7, which binary64 meets; at three limbs
$768u^3\lvert v\rvert$, with $2^{-866}$ and $16\eta$). The theorem is stated on the operands of one
lane (both canonical with values at least zero, or one the negation of such an expansion), and not
yet linked to the kernels' choice of lanes. The constant is not sharp: the probe's searches found
$127u^4\lvert v\rvert$ (section 14.4), and at most $75.7u^4\lvert v\rvert$ where the condition holds
(section 17). Outside the condition the bound is false, at results of ordinary size: in binary64
$x = y = (0.875, -2^{-1074}, 0, 0)$, an upper expansion of four limbs, give $v \approx 0.766$ and an
upper bound of $x \cdot y$, $(0.765625 + 2^{-53}, -(2^{53} - 1)2^{-106}, 0, 0)$, about
$1.3u^2\lvert v\rvert$ above it: the accuracy of two limbs (the products of a head by a tail round up
to zero, the product of the two tails up to $\eta$, and the head goes up by one unit in the last
place, which the second limb takes back but for one unit in its own; `gen/tests/test_upward4.py`
pins it). The containment holds there too. And the network has no such bound for every number of
limbs: the generic product's is false from six limbs, and five limbs are neither proved nor refuted.

**What it does not have**, because no four-limb kernel computes it: division, square root, the hull
and the intersection, membership and inclusion, the comparisons and the relations but
`ieee1788::less` and `strictLess`, `is_whole()` and
`certainly_zero()`, the conversion to the default type as a member (`x.to_interval()`; the function
`kairn::upward::to_interval(x)` is there), and the functions on arrays of a negation or with a
number; nor a midpoint, `split`, a `Ball`, or anything `constexpr`. Each fails to compile with a
message that says so; the tests compile each (`api.upward4.reject.*`). Of the functions of stage
S1, the type does not have what two limbs do not (the integer roundings, `magnitude()` and
`mignitude()`, `is_singleton()`, `ieee1788::precedes` and `strictPrecedes`), for the same reasons
([What stage S1 leaves out](../developer/design/upward-multi.md#what-stage-s1-leaves-out)); each
fails to compile with a message that says so.

**Where it compiles.** As two limbs: GCC and Clang, on x86-64 with fused multiply-add and on AArch64,
which the tests run on Linux x86-64 and arm64 (GCC and Clang) and macOS arm64 (Apple clang); on x86-64 the generated header refuses a build
without FMA; with AVX2 the functions on arrays take four elements at a time; on another target, or
where `KAIRN_UPWARD_FORM=KAIRN_UPWARD_FORM_NUMBERS` forces it, the form of two numbers, with a
correctly rounded `std::fma`. **MSVC is refused** by an `#error` of the header, and clang-cl has never
been tested with it.

**The self-check.** In a file that includes `kairn/upward4.hpp` before the call,
`kairn::upward::self_test()` checks the kernels of four limbs too, after those of one and two: each
against the generator's interpreter on fixed operands, read through volatile objects and written as
literals; an operation merged with one before its scope, or moved below its end; each function on
arrays against the operator element by element.

```cpp
--8<-- "docs/examples/cpp/concepts_upward4.cpp:self_test"
```

**What it costs**, measured by the speed gate against the removed experimental header, at the
kernels of version 0.7.0, on an Apple M3 Max and an AMD EPYC 7452
([the measurements](../developer/results/bench-upward.md#four-limbs)): in loops a sum takes 14 ns on
the M3 and 26 to 27 ns on the AMD EPYC, a product 15 and 36 to 41 ns, a square 22 and 41 to 45 ns; a
3 by 3 determinant on points 459 and 728 to 764 ns, Horner of degree 8 438 and 532 to 566 ns; the
functions on arrays 11 to 18 ns per element. Against the removed header: the sums 0.89 to 0.96 of its
time on the AMD EPYC and 1.14 times on the M3; the products 1.04 to 1.37 times, the chains of
products 1.13 to 1.73 times, and the square 1.64 to 2.09 times (its listing is the product's network,
where the header had a square of its own). A loop of the operators over the arrays takes 2.4 to 3.4
times the functions on arrays on the AMD EPYC, and 0.98 to 1.31 times on the M3. Not measured: the
type against the default types and the round-up types of one and two limbs. With `float` (version
0.8.0, [the measurements](../developer/results/bench-upward.md#float-limbs)): the functions on
arrays take 0.51 to 0.65 of `double`'s time; an operation the time of `double` on the M3 (0.93 to
1.02), and on the AMD EPYC too for the sums, the determinant and Horner, but 1.27 to 1.59 times for
the products and squares, whose lowest partial products on operands of magnitude $2^{-8}$ fall in
binary32's subnormal range, a slow path of that processor (on the same operands scaled by $2^{50}$
the product takes `double`'s time).

**What is tested**, in the quick tier with the label `upward`: the exact checks of every operation
and function on arrays on random operands of twenty-two classes and on every pair of a list of
special values, in exact integer arithmetic (`api.upward4.check`, in each form of the registers and
in a checked build; on 200 000 cases per class in the full tier); the self-check in each form; a
scope in one file and the operations in another; the reports of a checked build; what must not
compile; the compiled kernels against the generator's interpreter, bit for bit, alone and composed
(`crosscheck.compiled.upward4`); the instructions of the compiled kernels (`objcode.upward4`); and a
consumer project, through `add_subdirectory` and through `find_package`
([Testing](../developer/testing.md#four-limbs)).

## Any number of limbs

`kairn/upward_k.hpp` (since version 0.10.0), which includes `kairn/upward4.hpp` (and through it the
headers of one and two limbs), and which no other header includes, adds the round-up interval of any number of limbs,
`kairn::upward::Interval<T, K>` with `T` `float` or `double` and `K` a number of limbs chosen at
compile time, and its functions on arrays on views `kairn::upward::View<T, K>`. `K = 2` and `K = 4`
are the types above, unchanged (the same classes, the same kernels: including the header changes
nothing of them); `K = 3` and every `K >= 5` run the *generic kernels* of
`include/kairn/gen/upward_generic.hpp`, printed as one C++ template for every `K` from the same
description as the Rocq model that their proofs are about (`gen/kairn_gen/upward_generic.desc`; the
owner's decisions 25 and 26 of the [design page](../developer/design/upward-k.md#decisions)). Each
bound is a sum of `K` limbs, about $53K$ bits with `double` and $24K$ with `float`, computed under
the rounding mode upward with the same scopes, options, checks and rules as one limb (every section
above holds of it, but where this one says otherwise), and stored as at four limbs: two upper
expansions of `K` limbs, $u_0, n_0, u_1, n_1, \ldots$ in memory, the same canonical states.

```cpp
--8<-- "docs/examples/cpp/concepts_upward_k.cpp:include"
```

**Which `K`.** `K` is at most `KAIRN_UPWARD_MAX_LIMBS`, 8 by default (the owner's decision of
2026-12-11): the kernels are expanded at compile time, and the product's code grows as $K^3$
([the cap](../developer/design/upward-k.md#the-cap-on-k)); a program that needs more defines the
macro before the header, the same in every file. Above it, and above the limb count
for which the product is proved for `T` ($4(K-1)^2 \le 2^p$: `K` at most 2049 with `float`,
47 453 133 with `double`, far above the cap), the type fails to compile with a message that says
which limit it hit. The names `Interval<T, 3>` and `Interval<T, K>`, `K >= 5`, are declared by
`kairn/upward_k.hpp`; naming them without it fails to compile with a message that says to include
it.

**What it has**, with the names of the types of one, two and four limbs:

- the constructors from one `T` or two (and `from_bounds`), `empty()`, `whole()`, `from_limbs` and
  `to_limbs`; the exact members `lower()`, `upper()`, `is_empty()`, `is_finite()`,
  `certainly_positive()`, `certainly_negative()` and `contains_zero()` (the one-limb kernels on the
  heads, each head the rounding upward of its bound);
- `+`, `-` and `*` of two intervals and with a `T` on either side, unary `-`, `+=`, `-=` and `*=`,
  `kairn::upward::sqr(x)`, and `kairn::upward::width(x)` and `radius(x)`, rounded up;
- the conversions, none implicit, all of the same `T`: `Interval<T, K>(y)` of an interval `y` of one,
  two or four limbs or of another number of limbs `J`, and `Interval<T, 1>(x)`, `Interval<T, 2>(x)`
  and `Interval<T, 4>(x)` of an interval `x` of `K` limbs. To more limbs the conversion is exact (zero
  limbs after the operand's); to fewer limbs it keeps each expansion's first limbs, which is the
  narrowest interval of that many limbs around the operand (rounded outward: the later limbs are at
  most zero). Each is moves only, in any mode; that these are their results is argued on the
  [design page](../developer/design/upward-k.md#any-number-of-limbs), not machine-checked.
  `kairn::upward::from_interval<K>(d)` of a default `kairn::Interval<T, 2>`, under the mode upward
  (the four-limb conversion's limbs, then zero limbs or its first `K`), and
  `kairn::upward::to_interval(x)` to it, under rounding to nearest (the bounds of the first two limbs);
- the functions on arrays `kairn::upward::add`, `sub` and `mul` on views of `2K` plain arrays,
  `View<T, K>(u, n, count)` with `u` and `n` two `std::array<T*, K>` (the limbs of the upper bounds,
  then those of the negated lower bounds), with the rules of one limb
  ([above](#the-functions-on-arrays)). Each element's result is the operator's, bit for bit: they run
  the operator's kernel element by element, in a loop of their own inside their own scope, with no
  SIMD form yet (decision 28 of the design page).

```cpp
--8<-- "docs/examples/cpp/concepts_upward_k.cpp:sign"
```

```cpp
--8<-- "docs/examples/cpp/concepts_upward_k.cpp:sign_call"
```

```text
--8<-- "docs/examples/cpp/concepts_upward_k.txt:2:5"
```

Two limbs cannot give the sign of the cube's $2^{-156}$, three limbs give it exactly; the fifth
power needs 261 bits, which four limbs, about 212, do not hold (their result contains $-2^{-260}$
and 0), and six limbs give it exactly.

```cpp
--8<-- "docs/examples/cpp/concepts_upward_k.cpp:convert"
```

```text
--8<-- "docs/examples/cpp/concepts_upward_k.txt:6:9"
```

```cpp
--8<-- "docs/examples/cpp/concepts_upward_k.cpp:arrays"
```

```text
--8<-- "docs/examples/cpp/concepts_upward_k.txt:10:11"
```

The program is
[`docs/examples/cpp/concepts_upward_k.cpp`](https://github.com/danielepanozzo/kairn/blob/main/docs/examples/cpp/concepts_upward_k.cpp),
which ctest builds with `kairn::upward` and `kairn::fma` under each contraction setting and whose
output it compares with the text above (`api.example.concepts_upward_k`).

**What is guaranteed.** Each generic kernel has a statement in the model of IEEE 754 with its
operations rounded upward, proved once for every number of limbs `k`
(`proofs/theories/IeeeUpwardK*.v`; the [proofs page](../proofs/index.md)): the sum and the
difference, the negation and the sum with a number for every $k \ge 2$ at every precision; the
product of two intervals, the square and the product by a number for every $k \ge 3$ with $4(k-1)^2
\le 2^p$, which binary32 and binary64 meet at every `K` the type allows. Each operation of the type
compiles without the marker `kairn::unverified` exactly where its kernel is proved at that `K` and
`T`. The statements are soundness: the result is canonical, empty exactly when an operand is, and
contains every value of the operation on members of the operands ($0 \cdot \infty = 0$); a bound is
finite only where the exact one is within $\Omega$. **They do not say how close the result is to
the exact one.** For the products none is claimed (the owner's decision 27): the generic product has
no bound relative to the result from six limbs on, even under the condition of four limbs. For the
sums, each bound exceeds the exact bound $v$ by at most $D_k(u^k\lvert v\rvert + u^{k+1}(\lvert
x\rvert + \lvert y\rvert))$, proved in the real model for every $k \ge 3$ (`gadd_excess_mixed`, as
at [four limbs](#four-limbs)) and not carried to the IEEE statements. The conversions between limb
counts and the members on the heads have no kernel of their own: they move limbs, and what they
give is argued, not machine-checked; the functions on arrays are loops of the kernels.

Its limits are those of four limbs: `float` and `double` only; GCC and Clang, on x86-64 with fused
multiply-add and on AArch64, or the form of two numbers elsewhere; **MSVC is refused**. With GCC the
kernels of five limbs and more are each compiled as one flattened function, and those of three and
four limbs inlined into the caller (`KAIRN_UPWARD_FLATTEN_FROM`, 5 with GCC and never with Clang,
which inlines them at every `K`).

**What it does not have**, as four limbs: division, square root, the hull and the intersection,
membership and inclusion, the comparisons and relations, `is_whole()` and `certainly_zero()`, the
member `x.to_interval()`, the functions on arrays of a negation or with a number, an operation that
mixes two formats or two numbers of limbs; each fails to compile with a message that says so
(`api.upward_k.reject.*`). The functions of stage S1 but `sqr` and `width` (`abs`, `min`, `max`, the
integer roundings, the magnitude and the mignitude, `is_singleton()`, `is_common()` and the order
relations: [The functions of an interval](#the-functions-of-an-interval)) have no overload of this
type; a call does not compile, with the compiler's own message.

**The self-check.** In a file that includes `kairn/upward_k.hpp` before the call,
`kairn::upward::self_test()` checks the generic kernels too, after those of one, two and four limbs:
each of the seven at three and five limbs, `double` and `float`, against the generator's
interpreter on fixed operands read through volatile objects and called through functions that are
never inlined, and on the first three of those operands written as literals and inlined; the
conversions between limb counts; and each function on arrays against the operator, element by
element.

```cpp
--8<-- "docs/examples/cpp/concepts_upward_k.cpp:self_test"
```

**What it costs**, measured on 2026-12-11 on an Apple M3 Max and an AMD EPYC 7452 against the types
of two and four limbs in the same runs ([the measurements](../developer/results/bench-upward.md#any-number-of-limbs)):
three limbs take 0.57 to 0.75 of the four-limb type's time for a sum and 0.23 to 0.61 for a
product; five limbs 1.3 to 2.1 times its time for a sum and 1.6 to 3.1 for a product, eight limbs
2.4 to 4.0 and 6.5 to 17. A sum grows about linearly with `K` (8 to 59 ns from three limbs to eight
on the M3, in loops of `double`), a product about as $K^3$ (7 to 261 ns). With GCC the kernels of
five limbs and more, each called as one function rather than inlined, take 1.06 to 1.59 times Clang
18's. `float` takes the time of `double` (0.95 to 1.11; the products at five limbs on the AMD EPYC
1.14 to 1.26), and the functions on arrays, loops of the scalar kernels with no SIMD form, about the
time of a loop of the operators: on the AMD EPYC those of three limbs take 1.5 to 4.1 times the
packed ones of four limbs. To compile: a file with every operation of the type at `K` limbs, 0.8 to
2 seconds from three limbs to eight, the default cap, with Apple clang on the M3 and 4 to 24 seconds
with GCC 13 and Clang 18 on the AMD EPYC; with the cap raised, half a minute to 26 minutes at
sixteen ([the cap](../developer/design/upward-k.md#the-cap-on-k)); a file that
calls `kairn::upward::self_test()` with `kairn/upward_k.hpp` included takes 6 to 9 seconds more at
`-O2` on the M3, for the self-check of the generic kernels at three and five limbs.

**What is tested**, in the quick tier with the label `upward`: the exact checks of every operation,
member, conversion and function on arrays at three, five, six and eight limbs, `double` and `float`,
on random operands of twenty-two classes and on every pair of a list of special values, in exact
integer arithmetic (`api.upward_k.check.K3` and the others; in the two-number form and in a checked
build at three and five limbs; on 200 000 cases per class in the full tier); the self-check in each
form; a scope in one file and the operations in another; the reports of a checked build; what must not
compile; the compiled generic kernels against the generator's interpreter, bit for bit
(`crosscheck.compiled.upward_k.K3` and the others); the instructions of the compiled kernels, no
contraction under any setting (`objcode.upward_k.K3` and `.K5`; three to eight limbs in the full
tier); and a consumer project
([Testing](../developer/testing.md#any-number-of-limbs)). The generator's suite compiles the
template at two to eight limbs with each compiler and compares it with the interpreter, and at four
limbs with the shipped kernels, bit for bit.
