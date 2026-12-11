# One description, printed as the Rocq model and as the C++ template for any K (steps G4 and G4b)

**EXPERIMENT (steps G4 and G4b), now shipped (step G5).** This page records the two steps as they
were run; since step G5 the template is part of the library, and the names below are the old ones:

| In this page (steps G4, G4b) | Since step G5 |
|---|---|
| `printed/upward_generic_printed.hpp`, written by `kairn-gen generic` | `include/kairn/gen/upward_generic.hpp`, written by `kairn-gen build` (`gen/kairn_gen/upward_generic_cpp.py`) and covered by `kairn-gen check`; shipped by `kairn/upward_k.hpp`, the public `kairn::upward::Interval<T, K>` ([docs/developer/design/upward-k.md](../../docs/developer/design/upward-k.md), "Any number of limbs") |
| namespace `ugp` | `kairn::gen::upward_generic`, everything that computes in an unnamed namespace (internal linkage) |
| macros `UGP_INLINE`, `UGP_OPAQUE`, ...; `UGP_BARRIER` | `KAIRN_DETAIL_UG_INLINE`, `KAIRN_DETAIL_UG_OPAQUE`, ...; `KAIRN_DETAIL_UPWARD_BARRIER` of `kairn/upward.hpp` |
| `UGP_FLATTEN_FROM` | `KAIRN_UPWARD_FLATTEN_FROM` (the same values) |
| `cpp/contraction.py`, `cpp/contraction.cpp` | `tests/objcode/upward_k.py`, `tests/objcode/upward_k_unit.cpp` (CTest `objcode.upward_k.K*`) |
| `cpp/tiny.hpp` | `gen/tests/upward_generic_tiny.hpp` |

The tools of `cpp/` built with `-DUG_PRINTED` read the shipped header (`cpp/build.sh`).

**Changed by step G7a (2026-12-11).** The Rocq model is no longer printed here: `kairn-gen build`
prints it as `proofs/gen/UpwardKModel.v` (`gen/kairn_gen/upward_generic_proofs.py`), with the
statements, the audit and the claims, all compared by `kairn-gen check`, and the proofs are part of
`make -C proofs` ([G7A-NAMES.md](G7A-NAMES.md)). `printed/GenDefs.v`, `printed/GenDefsSame.v`,
`printed/check_rocq.sh` and the hand-written `rocq/GenDefs.v` are removed: the proofs compile on the
printed model itself, so the conversion check has nothing left to compare. `kairn-gen generic`
prints the C++ template only, `include/kairn/gen/upward_generic.hpp` since step G5 (which
`kairn-gen build` writes too). Section 2 below, what must be trusted, holds as written; the
documentation's version of it is the design page's
[Every number of limbs](../../docs/developer/design/upward-k.md#every-number-of-limbs). The rest of
this note is step G4b's, as it was.

Labels as in [README.md](README.md): *machine-checked*, *measured*, *argued*.

## 0. In short

1. **One description, two printers.** `gen/kairn_gen/upward_generic.desc` (483 lines) writes the
   networks and the interval kernels of the round-up interval once, with their loops kept, in a
   small subset of Gallina (`gen/kairn_gen/glang.py`). `python3 gen/kairn-gen generic` prints it as
   the Rocq model `printed/GenDefs.v` and as the C++ template `printed/upward_generic_printed.hpp`
   (`ugp::Kernels<Ops, K>`, any `K >= 2`, every loop expanded at compile time, no `for`, no unroll
   pragma); `--check` fails when a printed file is stale.
2. **The printed Rocq model is the proved one.** Each of the 48 definitions of the probe's
   `rocq/GenDefs.v` (step G1's included) is, in the printed model, equal to it by conversion
   (`printed/GenDefsSame.v`, one `reflexivity` each), and the probe's proofs (`GenSum.v` to
   `GenAudit.v`: the sums and, since step G1, the product, the square and the product by a number
   for every k >= 3) compile unchanged on a copy whose `GenDefs.v` is the printed one, with the
   four allowed axioms and no `Admitted` (*machine-checked*, `printed/check_rocq.sh`, Rocq 9.0.1 on
   an AMD EPYC 7452).
3. **The printed template is the prototype, bit for bit.** On every case run, the template's
   results are the prototype's (`cpp/upward_generic.hpp`) bit for bit; they are the listings of
   `upward_k.py` traced at K = 2..8 and run by the interpreter, bit for bit; at K = 4 they are the
   shipped kernels' (*measured*, [4](#4-checks)). The register form of `float` (`RegOpsF`, step G4b,
   SSE and NEON), which the prototype does not have, is checked the same way.
4. **Compile time (step G4b).** Every compiler measured compiles the seven kernels at K = 8 in
   seconds, about the prototype's time: in the register form of `double` GCC 13 in 4.2 s (509 s in
   step G4), Clang 18 in 10 s (21 s), Apple clang in 1.3 s, GCC 16 in 2.2 s; in the two-number form
   of `double` GCC 13 in 13 to 21 s (the prototype 21 to 33 s, the shared EPYC's load varying),
   Clang 18 in 11 to 18 s, Apple clang in 2.2 s, GCC 16 in 6.1 s. The tests' runner, all forms at
   one K, builds at K = 8 in 57 s with GCC 13 (in step G4 not finished in 55 minutes), 61 s with
   Clang 18, 11 s with Apple clang and 26 s with GCC 16, so every K runs in the quick tier. How: the
   networks printed twice (forced inline below K = 5 with GCC, flattened from 5), every argument
   and every name of a value bound by reference, and the rest of a list in a match a view of it,
   not a copy; no result changed ([the inlining](#the-inlining-two-copies-of-the-networks-step-g4b),
   [5](#5-compile-time-speed-and-size)).
5. **Speed and size.** On the Apple M3 Max (a quiet machine) the sums run at the prototype's speed
   and the products at K >= 6 13 to 34% more slowly, as in step G4; on the shared EPYC the ratios
   scatter around 1. The register form's code is within 3 to 7% of the prototype's at K = 8, the
   two-number form's within 0 to 15%; no kernel has a loop at any K
   ([5](#5-compile-time-speed-and-size)).
6. **The product barrier stays on every product.** The object-code rule of the shipped kernels
   (`cpp/contraction.py`: no contraction under `-ffp-contract=on` or `fast`) holds for the
   template's kernels with four compilers at K = 3..8, `-O0` to `-O3`; without the barrier GCC
   contracts the square's products in the two-number form. The prototype's narrower set passes the
   same check, but the printed code would gain at most what removing every barrier gains (10 to 20%
   in `mul` at K >= 6 with Apple clang, nothing measurable with GCC 16) from it: not proposed ([the
   product barrier](#the-product-barrier)).

## 1. The pipeline

| File | What |
|---|---|
| `gen/kairn_gen/upward_generic.desc` | The description: `rocq/GenDefs.v` as it is, with the C++-only marks (`@cold`) and the pair notation of the kernels (`X{XU,XN}`). |
| `gen/kairn_gen/glang.py` | The language: parser, type checker (types, and three kinds of booleans), the Rocq printer and the projection of a kernel onto its lanes. |
| `gen/kairn_gen/glang_cpp.py` | The C++ printer (the lazy lowering of the kernels, the path facts, the references). |
| `gen/kairn_gen/upward_generic_prelude.hpp` | The fixed C++ part, copied verbatim before the printed networks: the policies of operations (`RegOps`, `RegOpsF`, `NumbersOps`), the compile-time helpers and the lists (with the views), the barriers, the inlining's switches. |
| `gen/kairn_gen/upward_generic.py` | The step `kairn-gen generic`: reads, checks, prints the three files below. |
| `printed/GenDefs.v` | The Rocq model, printed. |
| `printed/GenDefsSame.v` | Printed: one lemma per definition of the hand-written model, the printed one equal to it by `reflexivity`. |
| `printed/upward_generic_printed.hpp` | The C++ template, printed (prelude, then the networks twice, `ugp::Net<Ops>` and `ugp::NetF<Ops>`, then the kernels, `ugp::KernelsI<Ops, K>` and `ugp::KernelsF<Ops, K>`, and `ugp::Kernels<Ops, K>`, which is one of them by K: the eight entry points). |
| `printed/check_rocq.sh` | The Rocq checks of point 2. |
| `gen/tests/test_upward_generic.py` | The language, the model against the hand-written one, the printed files fresh, the structure of the C++ (no loop, the barriers, the cold functions), the listings at every K. |
| `gen/tests/test_upward_generic_cxx.py`, `upward_generic_runner.cpp` | The template compiled at K = 2..8 against the listings by the interpreter, and at K = 4 against the shipped kernels (one test class per K). |
| `cpp/contraction.py`, `cpp/contraction.cpp` | The object-code rule of the shipped kernels (no contraction) on the template's kernels (step G4b). |

`upward_k.py` is generic in K too (step G4's first commit): `upward_k.listing_at('upward_add_6')`
traces the sum at six limbs, and so for every kernel and K; the output at K = 4 is unchanged.

## 2. What must be trusted

The printers are not trusted: their output is checked (Rocq: by conversion against the
hand-written model, and by the proofs compiling; C++: by the differential tests of
[4](#4-checks)). What a differential test cannot cover, every K and every input, rests on each
construct meaning the same in its two printed forms. That set is fixed and small; it is audited
once, not per kernel. It is this table, the prelude, and the projection below.

### The constructs

| Construct | Rocq (printed as written) | C++ (the template) |
|---|---|---|
| `Definition f (x : A) : B := e` | the same | `static auto f(const auto& x)`, a member of `ugp::Net<Ops>` (and of `NetF<Ops>`: [below](#the-inlining-two-copies-of-the-networks-step-g4b)); a cold function's parameters by value |
| `Fixpoint` (structural, on a list or a nat) | the same | the same function; each recursive call is another instantiation at a smaller length or nat, a type, so the recursion is unfolded by the compiler and ends with the types |
| `Section` with `Variables P Q : list float` | after `End`, the definitions that use them take them first | they are the first parameters of the definitions that use them, passed implicitly within the section |
| `float` | `binary_float prec emax` | `Ops::V` |
| `list float` | `list float` | `std::array<V, N>`, N fixed by the types; the rest of a list in a match, a view of it (`ugp::view`: [below](#the-inlining-two-copies-of-the-networks-step-g4b)) |
| `nat`; `bool` on nats; a list or tuple of nats | `nat`, `bool`, `list`, `prod` | an empty object whose type is the value: `ugp::nat<n>`, `sbool<b>`, `slist<...>`, `T2`/`T3`: evaluated by the compiler |
| `bool` from a comparison of floats (a mask) | `bool` | `Ops::M` |
| `bool` of a kernel (from `all`, `any`, or a test of a scalar input) | `bool` | `bool` |
| `A * B` (values) | `prod` | `ugp::T2<A, B>`, `T3` |
| `let x := e in b` | the same | `auto x = e;`, or `const auto& x = e;` when e is a name, a tuple's field or a list's element (in a kernel, at the first use: below) |
| `let '(a, b) := e in` | the same | `auto t = e; const auto& a = t._0; const auto& b = t._1;` |
| `match` on a list, a nat, a static list (nested patterns, `as`, several scrutinees) | the same | an `if constexpr` chain on the lengths and values, in the clauses' order, the first that matches; a `static_assert` when none does |
| `if` on a static boolean | `if` | `if constexpr` |
| `if` on a mask | `if` (a select) | `ugp::sel(m, a, b)`: both values computed, chosen per lane (`Ops::sel`; on arrays and tuples, element by element) |
| `if` on a kernel's boolean | `if` | a C++ conditional (`?:` or `if`): only the branch taken is computed |
| `fun x => e`; a function as a value | the same; its name | a lambda (`[&](auto x)`, always inline); `UGP_FN(f)` |
| `map`, `flat_map`, `seq`, `rev`, `repeat`, `combine`, `fold_left`, `nth`, `hd`, `tl`, `length`, `++`, `::`, `fst`, `snd` | Stdlib `List` | the prelude's function of the same name over `std::array` (or a view of one) or `slist`: one pack expansion over the indices each (`ugp::map`, `ugp::nth`, ...); `nth i l d` with i past the end is `d`, as in Rocq |
| `S`, `Nat.pred`, `-`, `Nat.max`, `Nat.leb`, `Nat.ltb`; `andb`, `orb`, `negb`, `&&` on statics | Stdlib | the prelude's `constexpr` functions on `nat<n>`, `sbool<b>` (truncated subtraction as Rocq's) |
| `andb`, `orb`, `negb` on masks; on a kernel's booleans | `andb` ... | `Ops::and_`, `or_`, `not_`; `&&`, `\|\|`, `!` (see the lazy lowering) |

### The operations

Each operation of the model is one function of the policy `Ops`:

| Model | Rocq (the model's notations) | `Ops` | `NumbersOps<A>` | `RegOps` SSE2 + FMA | `RegOps` NEON |
|---|---|---|---|---|---|
| `add_ru`, `sub_ru`, `mul_ru` | `IeeeUpwardOperations.*_ru` (rounding upward) | `add`, `sub`, `mulo` | `A::add` ... under upward | `_mm_add_pd` ... | `vaddq_f64` ... |
| `fma_ru`, `fms_ru` | `fma_ru`, `fms_ru` | `fma`, `fms` | `A::fma`, `A::fms` (`fma(a, b, -c)`) | `_mm_fmadd_pd`, `_mm_fmsub_pd` | `vfmaq_f64(c, a, b)`, `vfmaq_f64(-c, a, b)` |
| `min_nl`, `max_nl` | variables with `min_nl_ok`, `max_nl_ok` | `min`, `max` | `a < b ? a : b`, `a > b ? a : b` | `MINPD`, `MAXPD` | `FMINNM`, `FMAXNM` |
| `fabs`, `fneg` | `IeeeOperations.abs`, `neg` | `abs_bar` (`abs` in a comparison), `neg` | the sign bit | the sign bit (`andnot`, `xor`) | `vabsq_f64`, `vnegq_f64` |
| `fle`, `flt`, `feq`, `unord`, `le0` | comparisons; `le0` a variable | `le`, `lt`, `eq`, `unord`, `le0` | `<=` ... | `CMPLEPD` ... | compares; `le0` a test of the bits |
| `pzero`, `pinf`, `cmax`, `cnan` | +0, +inf, Omega, a NaN | `zero()`, `inf()`, `cmax()`, `nan()` | | | |

The machine forms of `min_nl`, `max_nl` and `le0` are those of the shipped kernels (the
interpreter's `sel`/`sel`/`cmp` for the numbers and SSE2, `nm`/`nm`/`bits+` for NEON), and the tests
compare each form with the interpreter in that form.

`RegOpsF` (step G4b) is the register form of `float`, the same operations on single precision, as
`include/kairn/gen/upward4.hpp` prints its float forms on the branch of the float kernels: on x86-64
one SSE register whose lanes 0 and 1 hold the pair (`MINPS`, `MAXPS`, `CMPLEPS` with zero,
`BLENDVPS`; `make`, `splat` and the constants put +0 in lanes 2 and 3, and the operations keep them
+0), on arm64 a register of two floats (`FMINNM`, `FMAXNM`, a test of the bits). A comparison may
set lanes 2 and 3 of a mask (the comparison of their zeros): only lanes 0 and 1 of a mask are read
(`lane0`, `all`, `any`), and every select is a blend. The float kernels of two and four limbs found
that a select whose first arm is a NaN, printed as the OR of the mask's bits, makes those lanes NaNs
(`or_selects` in `upward2_cpp.py` there); the template never prints a select so (its `sel` is always
the policy's blend), so the case does not arise. The tests run it as they run `RegOps`
([4](#4-checks)).

### The kernels: two lanes

A `Kernel` computes on the two lanes of an interval at once (lane 0 the upper bound's limbs, lane 1
the negated lower bound's). Its binders and lets name a pair and its lanes, `X{XU,XN}`, and it has
five operations of its own: `mk a b` (lane 0 of a, lane 1 of b), `swap`, `bcast0`, `bcast1`, and
`all`, `any` (both lanes' booleans).

- **In Rocq (the projection, `glang.py`):** a kernel is printed lane by lane, the only translation
  that is not a pretty-printing: a pair binder or let is two (`XU`, `XN`); an operation on pairs is
  the operation on lane 0 with the lane-0 operands, then on lane 1; `mk a b` is `a`'s lane 0 and
  `b`'s lane 1, `swap X` is `XN, XU`, `bcast0 X` is `XU, XU`; `all m` is `andb mu mn`, `any m`
  `orb mu mn`; an if on a pair of masks is, in lane i, an if on lane i; the result is the Rocq pair
  of its lanes. A value that is not a pair (a lane `XU`, a scalar input) is the same in both lanes.
- **In C++:** a pair is one `V` (or an array of them), both lanes computed by each operation; a
  lane `XU` used as a value is `pbcast0(X)` (both lanes hold `XU`, a value the same in both lanes,
  as in the projection); `mk` is `Ops::lanes01`, `swap` `Ops::swap`, `bcast0` `Ops::bcast0`, `all`
  and `any` `Ops::all`, `Ops::any`; a kernel's boolean taken from a mask that is the same in both
  lanes is its lane 0 (`Ops::lane0`).

These agree because every operation of the policy is lane-wise (it computes lane 0 from the
operands' lanes 0 and lane 1 from their lanes 1), which is the one fact about the policies the
projection uses.

### The lazy lowering of a kernel, and `@cold`

In a kernel body, a let is computed where it is first used, on the path that uses it (the values
are pure, so computing them later or not at all does not change a result). An `andb` or `orb` on
kernel booleans whose second operand calls a function of the description, and an `if` on a kernel's
boolean whose branches do, are printed as C++ branches, so that the slow paths (the guard's
fallbacks, the product's special cases) run only when taken, as in the prototype and the shipped
kernels. A definition marked `@cold` (the guard's fallback `guard`, `mul_special_k`) is never
inlined, with a barrier on its inputs and its outputs. `@cold` means nothing in Rocq.

**Path facts** (step G4b). A kernel's boolean already decided on the path (tested by an enclosing
branch, or fixed by one on a conjunction that held or a disjunction that failed, or by its
negation) is not tested again: its branch is printed alone. In `mul` the lowering had printed the
product's network (`product2`) five times, two of them on paths that no input takes (behind a test
of `zz` where `zz` was already known false); now three times. The values are unchanged (a branch
whose condition is known takes the same arm either way).

### The inlining: two copies of the networks (step G4b)

Each function of the networks is a template, its recursive calls other instantiations: a kernel at
K is a tree of some hundreds of small functions, which must all be inlined into the kernel (a call
left in the networks costs about what the operation does). The printer prints the networks twice,
the same bodies (`test_two_copies` checks it line by line):

- `Net<Ops>`: every function and lambda forced inline (`UGP_INLINE`, `always_inline`); its kernels
  `KernelsI<Ops, K>` forced inline too;
- `NetF<Ops>`: the functions plain `inline`; its kernels `KernelsF<Ops, K>`, those that round (`neg`
  is `KernelsI`'s), and its cold functions `flatten` (every call in them inlined, recursively).

`Kernels<Ops, K>` is `KernelsI` below `UGP_FLATTEN_FROM` and `KernelsF` from it: 5 with GCC; with
Clang never (1000), whose `flatten` inlines only the calls written in the function, not those of
what it inlines, and which compiles the forced copy at every K in seconds. The same operations in
the same order either way; the tests run both (GCC: `KernelsI` at K = 2..4, `KernelsF` at 5..8).

Why ([5](#5-compile-time-speed-and-size)): forced inline, GCC 13 on x86-64 expands and optimizes
each intermediate instantiation of the recursions bottom up, each a function of its own that is then
inlined into the next: the seven kernels took 509 s at K = 8 (`-ftime-report` at K = 6: the
inliner's heuristics and the alias walks of the early value numbering, 8.5 s and 6.1 s of 20 s).
`flatten` expands each kernel once. But GCC skips the flattening of a function that is also
`always_inline`, so a flattened kernel is a call: at K = 3 the call and the code GCC makes of the
flattened body ran `mul` 1.6 times as slowly as the forced copy, at K = 4 1.2 times, at K = 5 at the
same speed (GCC 13, an AMD EPYC 7452, the machine shared), hence the threshold.

**References.** Flattened, GCC 13 copied the large arrays of the functional code in blocks (`rep
movsq`: each list a new `std::array`, each tuple a new struct, passed and bound by value), which the
forced copy had broken into registers. The printer now binds by reference what is already a value:
every parameter `const auto&` (a cold function's by value: its barrier pins a copy), and every let
whose value is a name, a tuple's field or a list's element `const auto&` (`decl_of` in
`glang_cpp.py`); a value computed by an expression stays `auto`.

**Views.** A recursion on a list (`match l with t :: l' => ... f l' ...`) had bound the rest `l'` to
a new array, a copy of all but the head, at each step: a sum over K terms copied K - 1, then K - 2
... elements, and the copies passed on as arguments. GCC's scalar replacement of aggregates (the
pass that breaks an array into registers) follows the parts of an array through a bounded number of
such copies (`--param sra-max-propagations`, 32), then keeps it in memory: in the two-number form
(`Two`, two scalars per element) GCC 16's `mul` at K = 8 had a 38 KB stack frame and twice the
prototype's code, and GCC 13 took 39 s for the seven kernels at K = 8. The rest is now a view of the
list (`ugp::view<X, N>`, a pointer to the element after the head; `ugp::drop`), and the prelude's
list functions take an array or a view alike. A view never outlives its list: it cannot be copied
(its copy constructor is deleted), so a function cannot return it or take it by value, and a tuple
or `tl` that holds one makes it an array; `drop` of a temporary array does not compile. The values
are unchanged (the same elements read); the two-number form's `mul` at K = 8 is now 87 KB (GCC 16;
the prototype's 78 KB), its frame 10.6 KB.

### The barriers (the prelude)

- `UGP_BARRIER`, an empty volatile `asm` on the value's register: on every input and output of the
  entry points (none in `neg`, rule U4' of `docs/developer/design/upward-k.md`), on the inputs and
  outputs of the cold functions, and on each sign change that may reach a rounded operation: every
  `fneg` (`Ops::neg`), and every `fabs` that is not directly the operand of a comparison
  (`Ops::abs_bar`: one, |t| in the product with a number, where the shipped kernel and the
  prototype have theirs; the absolute values only compared are `Ops::abs`, without).
- `UGP_OPAQUE`, an empty `asm` that is not volatile, on every product (`mul_ru` is `Ops::mulo`): the
  compiler cannot contract the product into a sum (rule U8) but may merge two equal products, which
  the model needs (it computes each product of level j twice, in `mterm` and in `eterm`). Rule U8
  asks for a barrier on every product that feeds a sum other than through `fma_ru`/`fms_ru`; here
  every product has one, a superset, so that the rule holds without the printer knowing where a
  product goes. `cpp/contraction.py` checks it on the object code as the shipped kernels' check does
  ([4](#4-checks)); [the product barrier](#the-product-barrier) gives its cost and why the narrower
  set is not proposed.

## 3. The description

The description is `rocq/GenDefs.v` as it is, its 48 definitions in the same words and the same
order (step G1's `upward_mul_num_k` included, its lets in G1's order), with two additions: the pair
notation of the kernels (`Kernel upward_add_k (X{XU,XN} Y{YU,YN} : state) : state`, where the
hand-written model has `XU XN YU YN : list float` and its two lanes written out), and `@cold` on two
definitions. Its comments are the hand-written model's. The parser and the checker refuse everything
outside the subset (the tests try some refusals: an unknown function or name, a body of another
type, an if on a float, a state outside a kernel, a pair binder without its lanes' names, a pair
where a float is expected, an unknown annotation, a definition given twice).

## 4. Checks

| Check | Cases | Result |
|---|---|---|
| `GenDefsSame.v`: each of the 48 hand-written definitions equal to the printed one by `reflexivity` (Rocq 9.0.1, `check_rocq.sh`) | all | *machine-checked* |
| The probe's proofs on the printed model: `GenSum.v`, `GenSumKernel.v`, `GenSumNum.v`, `GenMulSums.v`, `GenMulLane.v`, `GenMul.v`, `GenMulKernel.v`, `GenAudit.v` (step G1's among them), compiled unchanged | all | *machine-checked*: compiled; `GenAudit.v` prints the four allowed axioms for each of its seven theorems, no `Admitted` |
| `test_upward_generic.py`: the printed model parsed and compared, node for node, with the hand-written one (the 48 definitions); print then parse gives the same tree; the printed files fresh; the two copies of the networks the same; the barriers | all | pass |
| `test_upward_generic_cxx.py`: the template at K = 2..8, each with Clang and GCC, at `-O2 -ffp-contract=off` and `-O3 -ffp-contract=fast`, warnings as errors (`-Wshadow` included), against `upward_k.listing_at` at K run by the interpreter in the machine forms | per K, 8 kernels, 8 formats and forms (binary64 and binary32, each in the register and the two-number form; four tiny formats), random cases of every state kind, the products' operands near overflow, deep cancellations | pass, bit for bit, every K in the quick tier: on an AMD EPYC 7452 with GCC 13 and with Clang 18, K = 2..8, at the quick and at the full sizes (1000 random and 200 edge or deep cases per kernel, format and form); on the Mac with Apple clang 21 and GCC 16, K = 2..8, quick; and with Apple clang's address and undefined-behavior sanitizers, K = 2..8, quick |
| the same, at K = 4, against the shipped kernels of `include/kairn/upward4.hpp` | binary64, register form | bit for bit (add_num, mul_num: by value and state, the shipped ones fold their +0 limbs) |
| `cpp/check_tiny.cpp -DUG_PRINTED`: the exact oracle (validity, emptiness, containment, the bound by Omega) on the template's results, each also compared with the prototype's | GCC 13, an AMD EPYC 7452: exhaustive at K = 3, 4, 5 (seventeen formats of 1 to 3 bits, every canonical state, pair and number t: 70.7 billion cases), random at K = 3..8 (five formats per K, 20 million cases per kernel and format: 4.8 billion) | 0 failed but at K = 4 and precision 1, outside the proofs' 4 (k - 1)^2 <= 2^prec (1 030 164 cases of `mul` and `sqr`: the prototype's failures, kernel for kernel and invariant for invariant); 0 differ from the prototype |
| `cpp/check_b64.cpp -DUG_PRINTED`: binary64 (register and two-number forms) and binary32 (both forms; the register form against the prototype's two-number form, by value on arm64: [8](#8-surprises)) at K = 2..8, the oracle, the prototype, the shipped kernels at K = 2 and 4 | AMD EPYC 7452, GCC 13 and Clang 18: 500 000 cases per kernel, K, type and form (112 million each); Apple M3 Max with the address and undefined-behavior sanitizers: 3000, K = 2..7 (576 000) | 0 failed, 0 differ from the prototype; the shipped comparisons as the prototype's; no sanitizer report |
| `cpp/contraction.py`: the object-code rule of the shipped kernels ([the product barrier](#the-product-barrier)) | the template's kernels in four policies, K = 3..8, `-O0` to `-O3`; GCC 13, Clang 18, Apple clang 21, GCC 16 | no function differs |

Mutation checks (*measured*, by hand, on a copy): one changed operation in the description (a
`min_nl` made `max_nl`) makes the template differ from the listings on 1165 of 2408 lines at K = 3.
The product barrier removed: no differential test sees it (no case run reaches a contracted
product), but the object-code check does (`contraction.py --variant none`): GCC 13 and GCC 16
contract products of the square in the two-number form under `-ffp-contract=fast` at K = 4..8, `-O2`
and `-O3` (`sqr` at K = 4: 32 fused operations against 28, 231 additions against 236), in `double`
and in `float` (GCC 13 at K = 8 in `double` only); Clang 18 and Apple clang do not. Step G4's
statement here, that no contraction happens without the barrier, does not hold for GCC's two-number
form. `test_barriers` requires the barrier on every product.

### What differs from the prototype

No value: the results are the prototype's bit for bit on every case run. The code differs:

- **add_num** computes the sum with (t, +0, ...) also when t is not finite, then selects (the
  description's select on a kernel's boolean, a `?:`); the prototype branches and skips the sum.
  The pair (t, -t) is `lanes01` of two splats where the prototype negates one lane.
- **The products' barriers**: every product behind the opaque barrier; the prototype puts a
  volatile one on the leading product and on the middle products of each level only (rule U8's
  set).
- **The errors' products**: the description computes each product twice (`mterm` in level j, again
  in `eterm` for level j + 1); the compiler merges them (the same number of multiplications at
  K = 8), where the prototype keeps them in an array.
- **Negating one lane** (the product's case table, `map fneg` on a lane) negates a register whose
  two lanes are that lane, then recombines (`lanes01`): 16 more `fneg` in `mul` at K = 8.
- **The order**: each let computed at its first use, on the path that uses it, where the prototype
  computes in the order of `upward_k.py`.
- **`mul_special`** is a cold function called by the entry point (`@cold` in the description);
  the prototype inlines it.
- **Compile time**: about the prototype's since step G4b (GCC 13 faster, Clang 18 and Apple clang
  about twice as slow at K = 8; in step G4 GCC 13 took 78 times the prototype's time at K = 8:
  [5](#5-compile-time-speed-and-size)).
- **Lists**: each list a new `std::array`, each tuple a new struct (the rest of a list in a match a
  view of it), where the prototype updates arrays in place.

## 5. Compile time, speed and size

*Measured*, at `-O2 -frounding-math -ffp-contract=off` (`-mavx2 -mfma` on x86-64), on an Apple M3
Max (Apple clang 21, GCC 16) and on an AMD EPYC 7452 (GCC 13, Clang 18). The EPYC is shared (a load
of 80 to 140 on its 128 threads during these runs): its times are rough, to some 30%.

### Compile time

**The seven kernels in the register form** (`cpp/run_codesize.sh`: `add`, `sub`, `neg`, `add_num`,
`mul`, `mul_num`, `sqr` and their cold functions in one object; at K = 4 the unit also compiles the
shipped four-limb kernels), seconds:

| Compiler | | K = 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|
| GCC 13, EPYC | step G4 | 1.48 | 4.00 | 7.67 | 26.48 | 74.80 | 509.14 |
| | step G4b | 1.18 | 2.78 | 1.60 | 2.05 | 4.03 | 4.21 |
| | prototype | 1.01 | 2.30 | 1.78 | 2.66 | 4.20 | 6.51 |
| Clang 18, EPYC | step G4 | 1.66 | 3.31 | 2.72 | 4.38 | 7.90 | 20.61 |
| | step G4b | 1.22 | 3.05 | 1.89 | 2.75 | 4.15 | 10.44 |
| | prototype (step G4) | 2.09 | 3.14 | 2.69 | 2.28 | 3.39 | 4.73 |
| Apple clang 21, M3 Max | step G4 | 0.31 | 0.70 | 0.47 | 0.64 | 0.98 | 1.59 |
| | step G4b | 0.37 | 0.76 | 0.49 | 0.69 | 0.94 | 1.34 |
| | prototype | 0.28 | 0.63 | 0.36 | 0.44 | 0.57 | 0.76 |
| GCC 16, M3 Max | step G4 | 0.71 | 1.61 | 0.98 | 1.31 | 2.01 | 2.69 |
| | step G4b | 0.56 | 1.33 | 0.85 | 1.09 | 1.81 | 2.20 |
| | prototype | 0.56 | 1.03 | 0.65 | 0.89 | 1.24 | 1.73 |

**Each policy alone** (`cpp/contraction.cpp -DUG_ONLY=n`: the seven kernels of one policy), K = 8,
seconds, printed / prototype:

| Compiler | register, `double` | register, `float` | two numbers, `double` | two numbers, `float` |
|---|---|---|---|---|
| GCC 13, EPYC | 5.9 / 7.0 | 5.2 | 20.6 / 33.0 | 22.3 / 27.5 |
| Clang 18, EPYC | 9.3 / 6.8 | 8.4 | 17.5 / 14.9 | 13.3 / 6.4 |
| Apple clang 21 | 1.1 / 0.8 | 1.1 | 2.2 / 1.6 | 2.2 / 1.6 |
| GCC 16 | 1.9 / 1.8 | 1.9 | 6.1 / 4.5 | 5.7 / 4.4 |

The EPYC's times vary by up to 60% between runs: the same kernels an hour earlier, at a lower load,
took 3.7 / 6.7, 3.5, 12.9 / 20.9 and 18.9 / 24.6 s with GCC 13 and 6.8 / 3.0, 7.1, 11.4 / 7.0 and
11.3 / 6.5 s with Clang 18 (`g4b_policies.log` has K = 3..8 and the text sizes).

Before the views (step G4b's first two fixes only) the two-number form of `double` at K = 8 took
39 s with GCC 13, 15 s with Clang 18 and 17 s with GCC 16, for 565, 229 and 349 KB of code (now
13 to 21 s, 11 to 18 s and 6 s, for 375, 229 and 181 KB).

**The tests' runner** (`gen/tests/upward_generic_runner.cpp`: the eight kernels at one K in the four
policies of the hardware and over the tiny formats' emulation; built at `-O2` with warnings as
errors), seconds:

| Compiler | K = 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|
| GCC 13, EPYC | 4.6 | 7.1 | 11.9 | 11.0 | 19.8 | 36.6 | 56.9 |
| Clang 18, EPYC | 5.1 | 6.2 | 9.4 | 14.0 | 24.9 | 49.0 | 60.7 |
| Apple clang 21 | 1.2 | 1.5 | 3.1 | 2.7 | 5.5 | 6.7 | 10.8 |
| GCC 16 | 1.7 | 2.4 | 5.5 | 5.5 | 10.3 | 15.3 | 26.3 |

In step G4 GCC 13 took 4 s at K = 2, 28 s at K = 4, 96 to 120 s at K = 5, 283 to 290 s at K = 6, 975
to 1057 s at K = 7 and more than 55 minutes at K = 8 (stopped), Clang 18 4 to 33 s from K = 2 to 6,
55 s at K = 7 and 110 s at K = 8. So every K runs in the quick tier now (`QUICK_K = 8`). Apple
clang's runner with the address and undefined-behavior sanitizers builds in 74 s at K = 8.

### Size

The register form, bytes (`run_codesize.sh`; `mul`'s stack accesses in parentheses):

| Compiler | | `mul`, K = 4 | `mul`, K = 8 | the seven, K = 8 |
|---|---|---|---|---|
| GCC 13, EPYC | step G4 | 4595 (235) | 35963 (2382) | 75462 |
| | step G4b | 4655 (248) | 36731 (2414) | 78462 |
| | prototype | 4283 (181) | 34882 (2065) | 73588 |
| Clang 18, EPYC | step G4 | 3915 (149) | 32792 (1659) | 68595 |
| | step G4b | 3880 (145) | 32864 (1669) | 68664 |
| | prototype | 3672 (92) | 30382 (1352) | 64664 |
| Apple clang 21 | step G4 | 3420 (39) | 26980 (1745) | 59044 |
| | step G4b | 3420 (39) | 26964 (1742) | 58932 |
| | prototype | 3272 (40) | 26756 (1675) | 57440 |
| GCC 16 | step G4 | 2876 (56) | 23644 (1600) | 50576 |
| | step G4b | 2876 (68) | 23828 (1579) | 51748 |
| | prototype | 2728 (43) | 22628 (1274) | 49128 |

The template's code is within 3 to 7% of the prototype's at K = 8 (`mul` 1 to 8%), as in step G4; no
kernel of either has a loop at any K with any of the four compilers. The two-number form (text of
the seven, K = 8, printed / prototype): GCC 13 375 / 372 KB, Clang 18 229 / 229 KB,
Apple clang 130 / 120 KB, GCC 16 181 / 157 KB.

### Speed

`cpp/bench.cpp -DUG_PRINTED` (the register form, `double`; throughput, ns per operation; the
printed template's time over the prototype's, measured in the same run):

| Compiler | K | add | mul | sqr | add_num | mul_num | `mul`, ns: printed / prototype |
|---|---|---|---|---|---|---|---|
| Apple clang 21 | 3 | 1.04 | 0.74 | 1.12 | 1.14 | 1.22 | 7 / 9 |
|  | 4 | 1.02 | 0.88 | 1.05 | 1.09 | 1.00 | 18 / 21 |
|  | 6 | 1.02 | 1.22 | 1.22 | 1.06 | 1.18 | 97 / 79 |
|  | 8 | 1.03 | 1.20 | 1.23 | 1.09 | 1.17 | 255 / 213 |
| GCC 16 | 3 | 1.06 | 1.29 | 1.08 | 1.06 | 1.06 | 7 / 5 |
|  | 4 | 1.00 | 1.22 | 1.08 | 1.05 | 1.10 | 16 / 13 |
|  | 6 | 1.17 | 1.34 | 1.24 | 1.17 | 1.23 | 77 / 58 |
|  | 8 | 1.09 | 1.26 | 1.18 | 1.08 | 1.13 | 214 / 170 |
| GCC 13, EPYC | 3 | 0.91 | 1.07 | 1.19 | 0.97 | 1.22 | 23 / 21 |
|  | 4 | 1.21 | 1.46 | 1.19 | 1.02 | 1.31 | 58 / 40 |
|  | 6 | 1.46 | 1.31 | 1.35 | 1.41 | 1.36 | 212 / 162 |
|  | 8 | 1.67 | 1.50 | 1.58 | 1.56 | 0.83 | 542 / 361 |
| Clang 18, EPYC | 3 | 0.69 | 0.73 | 0.85 | 0.87 | 1.03 | 18 / 24 |
|  | 4 | 0.95 | 1.01 | 0.90 | 0.96 | 1.06 | 45 / 45 |
|  | 6 | 1.21 | 1.38 | 1.21 | 1.02 | 1.04 | 214 / 155 |
|  | 8 | 0.82 | 0.90 | 1.08 | 1.10 | 1.04 | 461 / 511 |

On the Mac, a quiet machine, the sums run at the prototype's speed (within 9% with Apple clang, 17%
with GCC 16) and the products at K >= 6 13 to 34% more slowly, as in step G4 (the same arithmetic,
more moves and stack accesses: the order in which the printed code computes); `mul` at K = 3 and 4
is faster with Apple clang. The EPYC's ratios scatter between runs of the same code (the prototype's
`mul` at K = 8 took 360 to 511 ns in the six runs below): they say "about the prototype's speed", no
more. Step G4b did not aim at speed; its changes left the register form's code within 4% of step
G4's (the size above).

### The product barrier

**Safety** (*measured*, `cpp/contraction.py`: the template's kernels in four policies compiled at
`-O0` to `-O3` with `-frounding-math`, and the fused multiply-adds, multiplications,
additions-subtractions and negated multiplications of each function counted under
`-ffp-contract=on` and `fast` against `off`, vectorization off, as `tests/objcode/` judges the
shipped kernels):

| | GCC 13 | Clang 18 | Apple clang 21 | GCC 16 |
|---|---|---|---|---|
| the template, the barrier on every product | 0 of 28 functions differ, K = 3..8, `-O0` to `-O3` | 0 | 0 | 0 |
| the template without the barrier (a control) | 2 of 28 at K = 4..7 and 1 at K = 8 (`double`), `-O2` and `-O3`: the two-number `sqr` under `fast` | 0 | 0 | 2 of 28 at K = 4..8, `-O2` and `-O3`: the two-number `sqr`, `double` and `float`, under `fast` |
| the prototype (rule U8's set: the leading product and the middle products of each level, volatile) | 0 of 21 | 0 | 0 | 0 |

So the barrier is needed (GCC contracts without it), and the prototype's narrower set is, by this
check, as safe for the prototype's code: its other products are the two ends of each level, which
reach a sum only through a min or a max, and the first of the chain, the addend of an `fma`.

**Cost** (`bench.cpp` on the printed header as printed, with the product barrier removed, and with
it volatile; `mul` at K = 6 and 8, ns per operation, throughput, the prototype in the same run):

| Compiler | `mul`, K = 6: every / none / volatile | `mul`, K = 8: every / none / volatile |
|---|---|---|
| Apple clang 21 | 1.22 / 0.98 / 1.16 | 1.20 / 1.09 / 1.13 |
| GCC 16 | 1.34 / 1.48 / 1.43 | 1.26 / 1.22 / 1.24 |
| GCC 13, EPYC | 1.31 / 1.31 / 1.25 | 1.50 / 1.13 / 0.98 |
| Clang 18, EPYC | 1.38 / 1.04 / 1.12 | 0.90 / 1.13 / 1.22 |

(the printed `mul`'s time over the prototype's in the same run; every: the barrier on every
product, as printed; none: removed, which GCC's contraction shows unsafe; volatile: every product's
barrier volatile, as the prototype's.)

Without any barrier the products would gain 10 to 20% in `mul` at K = 6 and 8 with Apple clang (the
barrier is then the whole gap to the prototype at K = 6), nothing measurable with GCC 16, and
nothing the EPYC's scatter separates: an upper bound for any narrower set. The narrower set itself
(the prototype's, opaque, on the printed header) measured no gain in step G4 (Apple clang, `mul` at
K = 8: 258 ns against 256). **Proposed: keep one rule, the barrier on every product.** A narrower
rule needs the printer to know which products feed a sum (a mark in the description, or the uses
traced), a second statement to trust, for at most that gain, on one compiler. The kind of the
barrier: volatile on every product ran 5% faster than the opaque one with Apple clang and the same
with GCC 16 (the opaque kind was chosen in step G4 so that the compiler may merge the products the
model computes twice); not changed, a measurement for G5.

## 6. Placement: a proposal

Not decided (step G5). Proposed:

- the description, the language and the printers stay in `gen/kairn_gen/` (where they are);
- the printed template goes to `include/kairn/gen/upward_generic.hpp`, beside the per-size
  generated headers, and `kairn-gen check` covers it as it covers them; the prelude becomes its
  fixed head (or `include/kairn/gen/upward_generic_prelude.hpp`, included);
- the printed model goes to `proofs/gen/GenDefs.v` (or `proofs/theories/` with the proofs) when the
  probe's proofs move to `proofs/`, and replaces the hand-written `rocq/GenDefs.v`; `GenDefsSame.v`
  is then dropped (there is one model);
- the public `kairn::Interval<T, K>` (decision 26) in a header of its own, choosing per K: the
  proved per-size kernels at K = 2 and 4, `ugp::Kernels` at every other K, in the form
  `KAIRN_UPWARD_FORM` chooses (the register form, `RegOps` or `RegOpsF`, or the two-number form);
- `cpp/contraction.py` joins the object-code check (`tests/objcode/objcode.py`, as `--upward2` and
  `--upward4`: the template's kernels in a unit of their own, judged by the same rule).

## 7. What G5 and G6 need

**G5, the public type** (`Interval<T, K>`):

- the dispatch above, and the type's operations as the shipped `upward4.hpp`'s (the rounding scope,
  the constructors, the predicates; the entry points' barriers are printed);
- `float`: `RegOpsF` (the register form) and `NumbersOps<HardArith<float>>` (the two-number form)
  exist and are checked; which one a platform takes is the float kernels' choice of two and four
  limbs (step F1 and its successor), to be followed;
- the proofs: the sums, the product, the square and the product by a number are proved for every
  k >= 3 (G1 to G3; the products under 4 (k - 1)^2 <= 2^prec, 8 bits at k = 8, within `float`'s
  24); the printed model is the proved one (`GenDefsSame.v`, the proofs compiled on it);
- the product barrier: one rule kept, the barrier on every product ([5](#the-product-barrier));
- compile time: solved for the four compilers measured, in both forms, at about the prototype's
  time ([5](#5-compile-time-speed-and-size)). The threshold `UGP_FLATTEN_FROM` is a measured choice
  (GCC 13 on x86-64, checked with GCC 16 on arm64); other GCC versions and targets are not
  measured, and a user may set it. The template is GNU C++ (attributes, `asm`), as the shipped
  round-up headers, which refuse MSVC;
- the views: a `ugp::view` lives only inside the networks: it cannot be copied, returned or
  stored, and a view of a temporary array does not compile, so the compiler refuses any use that
  could outlive its list; the entry points take and return arrays;
- the tests: every K runs in the quick tier ([4](#4-checks)); the emulated formats' arithmetic must
  stay out of line (`tiny::Arith`, `noinline`), or a flattened kernel inlines it at each operation.

**G6, the arrays** (*argued*; not printed): the shipped array functions run the network on four
intervals per AVX2 register (two per SSE2 or NEON register), the upper and the lower bounds in
separate registers, every select per element, and run the scalar kernel per element when the guard
fails for any element. For the printer this means:

- a policy whose `V` is the pair of a register of upper limbs and a register of negated lower
  limbs of several elements; `mk`, `swap`, `bcast0`, `bcast1` then exchange registers, not lanes;
- the kernel's booleans become per element: an `if` on a kernel's boolean cannot be a branch. The
  printer needs a second lowering of it: the fast path computed for all elements, and the test
  `all elements pass` (`all_lanes` in the shipped arrays) choosing between it and the scalar kernel
  per element; the description marks which `if` is the fast path's test (the guard's and the
  product's case table), or every such `if` becomes a select (both computed) and the slow paths run
  always (slower, but no new construct);
- in Rocq, nothing new: the array function is the scalar kernel mapped over the elements, a lemma
  per array function (the map), not a new model.

## 8. Surprises

- **`as` binds tighter than `::` in Rocq.** `match l with a :: b :: _ :: _ as z => z` binds z to
  the last tail, not to `b :: _ :: _`. The first printer printed `a :: (b :: _ :: _ as z')`, which
  Rocq reads as `a :: b :: _ :: (_ as z')`: the model's `test` then tested every limb against the
  third tail. The conversion check (`GenDefsSame.v`) found it; the AST comparison could not, since
  the parser read `as` the same wrong way. Fixed in the parser and the printer, with a test.
- **The listings at K have no `requires`.** `upward_k.listing_at` traces a kernel without the
  operands' preconditions, so random operands drawn from the listing are not canonical states; the
  tests draw their own (canonical states of every kind, per K).
- **The product barrier is not needed by these compilers** (no contraction happens without it,
  `-ffp-contract=fast` included), and the barrier on every product, with the order of the printed
  code, costs 14 to 21% at K >= 6 on arm64. Wrong for GCC (step G4b, below).
- **GCC 13 compiles the printed template very slowly** (step G4), and more so as K grows: nine
  times the prototype's time at K = 6 (26 s against 3 s), 509 s against 7.4 s at K = 8 for the
  seven kernels, where Clang 18 takes 21 s (Apple clang 1.6 s, twice the prototype's). The
  prototype, written with loops updating arrays in place, does not have the problem. Fixed in step
  G4b (below).
- **A sign change without its barrier.** The first printer put no barrier on `fabs`; the shipped
  `upward_mul_num_4` and the prototype pin |t| (rule U4'). No test can see it (the values are
  the same); reading the shipped kernel did. Now every `fabs` not directly compared is pinned, and
  `test_barriers` checks it.
- **GCC's `-Wignored-attributes`**: `std::array<__m128d, N>` drops the type's `may_alias`
  attribute and GCC warns (an error under the tests' `-Werror`); the prelude silences it for the
  template.

Step G4b:

- **The blow-up is GCC's on x86-64, not GCC's everywhere.** With every call forced inline, GCC 13
  and GCC 11 on the AMD EPYC are alike (`mul` alone at K = 6: 14.9 s and 13.4 s; GCC 13's seven
  kernels at K = 8: 509 s); GCC 16 on the Apple M3 Max compiles the seven at K = 8 in 2.7 s.
  Whether the version or the target makes the difference was not measured (no GCC 16 on x86-64
  here).
- **`always_inline` and `flatten` together: no flattening.** GCC's early inliner leaves a
  function's `flatten` to its out-of-line copy, which a forced-inline function never has: the
  attribute is silently ignored. A kernel can be flattened only as a function of its own, a call.
- **Flattening copies arrays.** GCC 13's flattened kernels copied the networks' arrays in blocks
  (`rep movsq`) where the forced copy had broken them into registers; binding by reference removed
  the copies.
- **Dead branches from the lazy lowering.** Lowering each let at its first use, on its path, printed
  tests whose outcome the path had already fixed: two of `mul`'s five copies of the product's
  network were unreachable. The path facts remove them.
- **G4's "cycle in `mul`" was not a loop.** GCC's tables of step G4 showed one cycle in `mul` (the
  prototype's at every K, the template's at K = 7): `codesize.py` took the call of the stack
  protector's failure, which does not return, as falling through into the block after it, which
  branches back. It now reads call targets from the relocations (`objdump -dr`): no kernel of
  either has a loop.
- **`flatten` reaches the tests' emulated arithmetic.** With the kernels flattened, GCC 16 compiled
  the tests' runner at K = 8 in 158 to 244 s, inlining the emulation of the tiny formats
  (`tiny::Arith`) at each of the kernels' operations; out of line (`noinline`) 50 s, and 26 s
  with the views.
- **GCC contracts without the product barrier.** The object-code check, run on a copy without
  it, finds GCC 13 and GCC 16 fusing products of the square into its sums in the two-number form
  under `-ffp-contract=fast` (K = 4..8): step G4's "not needed" held for the register form and for
  Clang only. The barrier on every product stays.
- **The two-number form was twice the prototype's size with GCC, and slow to compile.** Each step
  of a recursion on a list copied the list's rest; GCC's scalar replacement stops following the
  parts of the arrays through such copies after a fixed budget (`--param sra-max-propagations`, 32;
  its dump says so for the rests) and keeps them in memory (a 38 KB frame for `mul` at K = 8; with
  the budget raised to 4096, half the code). The register form (one vector per element, half the
  parts) was not affected: its frame was the prototype's. The rest of a list is now a view
  ([the inlining](#the-inlining-two-copies-of-the-networks-step-g4b)).
- **The register form of `float` on arm64 differs from the two-number form in the signs of
  zeros** (`FMINNM` against `a < b ? a : b`), as for `double`: the tests compare it with the
  interpreter in the NEON form, bit for bit, and `check_b64` with the prototype's two-number form
  by value there.
