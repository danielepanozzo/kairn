# One description, printed as the Rocq model and as the C++ template for any K (step G4)

**EXPERIMENT. Nothing here is part of the library or of its build.** The shipped generated files
(`include/kairn/gen/`, `proofs/gen/`, `gen/kernels/`) do not change: `python3 gen/kairn-gen check`
passes as before. The template is written under this directory; where it should go is a proposal
([6](#6-placement-a-proposal)), not a decision.

Labels as in [README.md](README.md): *machine-checked*, *measured*, *argued*.

## 0. In short

1. **One description, two printers.** `gen/kairn_gen/upward_generic.desc` (480 lines) writes the
   networks and the interval kernels of the round-up interval once, with their loops kept, in a
   small subset of Gallina (`gen/kairn_gen/glang.py`). `python3 gen/kairn-gen generic` prints it as
   the Rocq model `printed/GenDefs.v` and as the C++ template `printed/upward_generic_printed.hpp`
   (`ugp::Kernels<Ops, K>`, any `K >= 2`, every loop expanded at compile time, no `for`, no unroll
   pragma); `--check` fails when a printed file is stale.
2. **The printed Rocq model is the hand-written one.** Each of the 47 definitions of the probe's
   `rocq/GenDefs.v` is, in the printed model, equal to it by conversion (`printed/GenDefsSame.v`,
   one `reflexivity` each), and the probe's proofs (`GenSum.v` to `GenAudit.v`) compile unchanged
   on a copy whose `GenDefs.v` is the printed one, with the same axioms (*machine-checked*,
   `printed/check_rocq.sh`, Rocq 9.0.1 on an AMD EPYC 7452). The printed model has one definition
   more, `upward_mul_num_k` (the product with a number, which the C++ needs; no statement yet).
3. **The printed template is the prototype, bit for bit.** On every case run, the template's
   results are the prototype's (`cpp/upward_generic.hpp`) bit for bit; they are the listings of
   `upward_k.py` traced at K = 2..8 and run by the interpreter, bit for bit; at K = 4 they are the
   shipped kernels' (*measured*, [4](#4-checks)).
4. **Speed and size.** The sums run at the prototype's speed, the products too at K = 3 and 4; at
   K = 6 and 8 the products are 14 to 21% slower than the prototype's on an Apple M3 Max, and
   `mul`, `mul_num` 5 to 24% slower at K = 4..8 on an AMD EPYC 7452 ([5](#5-speed-and-size)).
   Code within 1 to 10% of the prototype's; no loop at any K. GCC 13 compiles the printed template
   far more slowly than the prototype (the seven kernels at K = 8: 509 s against 7.4 s; Clang 18:
   21 s against 4.7 s), a problem to solve before G5.

## 1. The pipeline

| File | What |
|---|---|
| `gen/kairn_gen/upward_generic.desc` | The description: `rocq/GenDefs.v` as it is, with the C++-only marks (`@cold`) and the pair notation of the kernels (`X{XU,XN}`), plus `upward_mul_num_k`. |
| `gen/kairn_gen/glang.py` | The language: parser, type checker (types, and three kinds of booleans), the Rocq printer and the projection of a kernel onto its lanes. |
| `gen/kairn_gen/glang_cpp.py` | The C++ printer. |
| `gen/kairn_gen/upward_generic_prelude.hpp` | The fixed C++ part, copied verbatim before the printed networks: the policies of operations, the compile-time helpers, the barriers. |
| `gen/kairn_gen/upward_generic.py` | The step `kairn-gen generic`: reads, checks, prints the three files below. |
| `printed/GenDefs.v` | The Rocq model, printed. |
| `printed/GenDefsSame.v` | Printed: one lemma per definition of the hand-written model, the printed one equal to it by `reflexivity`. |
| `printed/upward_generic_printed.hpp` | The C++ template, printed (prelude, then `ugp::Net<Ops>`, the networks, then `ugp::Kernels<Ops, K>`, the eight entry points). |
| `printed/check_rocq.sh` | The Rocq checks of point 2. |
| `gen/tests/test_upward_generic.py` | The language, the model against the hand-written one, the printed files fresh, the structure of the C++ (no loop, the barriers, the cold functions), the listings at every K. |
| `gen/tests/test_upward_generic_cxx.py`, `upward_generic_runner.cpp` | The template compiled at K = 2..8 against the listings by the interpreter, and at K = 4 against the shipped kernels (one test class per K). |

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
| `Definition f (x : A) : B := e` | the same | `static auto f(auto x)`, a member of `ugp::Net<Ops>`, inline (always) |
| `Fixpoint` (structural, on a list or a nat) | the same | the same function; each recursive call is another instantiation at a smaller length or nat, a type, so the recursion is unfolded by the compiler and ends with the types |
| `Section` with `Variables P Q : list float` | after `End`, the definitions that use them take them first | they are the first parameters of the definitions that use them, passed implicitly within the section |
| `float` | `binary_float prec emax` | `Ops::V` |
| `list float` | `list float` | `std::array<V, N>`, N fixed by the types |
| `nat`; `bool` on nats; a list or tuple of nats | `nat`, `bool`, `list`, `prod` | an empty object whose type is the value: `ugp::nat<n>`, `sbool<b>`, `slist<...>`, `T2`/`T3`: evaluated by the compiler |
| `bool` from a comparison of floats (a mask) | `bool` | `Ops::M` |
| `bool` of a kernel (from `all`, `any`, or a test of a scalar input) | `bool` | `bool` |
| `A * B` (values) | `prod` | `ugp::T2<A, B>`, `T3` |
| `let x := e in b` | the same | `auto x = e;` (in a kernel, at the first use: below) |
| `let '(a, b) := e in` | the same | `auto t = e; auto a = t._0; auto b = t._1;` |
| `match` on a list, a nat, a static list (nested patterns, `as`, several scrutinees) | the same | an `if constexpr` chain on the lengths and values, in the clauses' order, the first that matches; a `static_assert` when none does |
| `if` on a static boolean | `if` | `if constexpr` |
| `if` on a mask | `if` (a select) | `ugp::sel(m, a, b)`: both values computed, chosen per lane (`Ops::sel`; on arrays and tuples, element by element) |
| `if` on a kernel's boolean | `if` | a C++ conditional (`?:` or `if`): only the branch taken is computed |
| `fun x => e`; a function as a value | the same; its name | a lambda (`[&](auto x)`, always inline); `UGP_FN(f)` |
| `map`, `flat_map`, `seq`, `rev`, `repeat`, `combine`, `fold_left`, `nth`, `hd`, `tl`, `length`, `++`, `::`, `fst`, `snd` | Stdlib `List` | the prelude's function of the same name over `std::array` or `slist`: one pack expansion over the indices each (`ugp::map`, `ugp::nth`, ...); `nth i l d` with i past the end is `d`, as in Rocq |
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
  product goes ([5](#5-speed-and-size): the cost).

## 3. The description

The description is `rocq/GenDefs.v` as it is, its 47 definitions in the same words, with three
additions: the pair notation of the kernels (`Kernel upward_add_k (X{XU,XN}
Y{YU,YN} : state) : state`, where the hand-written model has `XU XN YU YN : list float` and its two
lanes written out), `@cold` on two definitions, and `upward_mul_num_k`. Its comments are the
hand-written model's. The parser and the checker refuse everything outside the subset (the tests
try some refusals: an unknown function or name, a body of another type, an if on a float, a state
outside a kernel, a pair binder without its lanes' names, a pair where a float is expected, an
unknown annotation, a definition given twice).

## 4. Checks

| Check | Cases | Result |
|---|---|---|
| `GenDefsSame.v`: each of the 47 hand-written definitions equal to the printed one by `reflexivity` (Rocq 9.0.1, `check_rocq.sh`) | all | *machine-checked* |
| The probe's proofs on the printed model: `GenSum.v`, `GenSumKernel.v`, `GenSumNum.v`, `GenMul.v`, `GenAudit.v`, compiled unchanged | all | *machine-checked*: compiled, the axioms printed by `GenAudit.v` unchanged (the standard four, and the product's lane lemma Admitted, as before) |
| `test_upward_generic.py`: the printed model parsed and compared, node for node, with the hand-written one (the 47 definitions); print then parse gives the same tree; the printed files fresh | all | pass |
| `test_upward_generic_cxx.py`: the template at K = 2..8, each with Clang and GCC, at `-O2 -ffp-contract=off` and `-O3 -ffp-contract=fast`, warnings as errors (`-Wshadow` included), against `upward_k.listing_at` at K run by the interpreter in the machine forms | per K, 8 kernels, 7 formats and forms (binary64 register and two-number, binary32, four tiny formats), random cases of every state kind, the products' operands near overflow, deep cancellations | pass, bit for bit: on an AMD EPYC 7452 at the full sizes (1000 random and 200 edge or deep cases per kernel, format and form) K = 2..7 with Clang 18 and GCC 13 and K = 8 with Clang 18 (GCC 13 at K = 8 stopped after 55 minutes of compiling), and at the quick sizes K = 2..5 with both; on the Mac (Apple clang) K = 2..5, quick |
| the same, at K = 4, against the shipped kernels of `include/kairn/upward4.hpp` | binary64, register form | bit for bit (add_num, mul_num: by value and state, the shipped ones fold their +0 limbs) |
| `cpp/check_tiny.cpp -DUG_PRINTED`: the exact oracle (validity, emptiness, containment, the bound by Omega) on the template's results, each also compared with the prototype's | Apple M3 Max: K = 3..8, formats (p, emax) = (2, 6), (5, 16), (11, 21), 200 000 random cases per kernel: 28.8 million | 0 failed, 0 differ from the prototype |
| `cpp/check_b64.cpp -DUG_PRINTED`: binary64 (register and two-number forms) and binary32 (two-number form) at K = 2..8, the oracle, the prototype, the shipped kernels at K = 2 and 4 | AMD EPYC 7452, Clang 18: 500 000 cases per kernel, K, type and form (84 million); Apple M3 Max: 100 000 (16.8 million) | 0 failed, 0 differ from the prototype; the shipped comparisons as the prototype's |

Mutation checks (*measured*, by hand, on a copy): one changed operation in the description (a
`min_nl` made `max_nl`) makes the template differ from the listings on 1165 of 2408 lines at
K = 3. Not detected by any test: the product barrier removed. With these compilers and networks no
contraction happens without it (each product has more than one use); the structural test
`test_barriers` requires it.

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
- **Compile time**: twice the prototype's with Apple clang at K = 8, four times with Clang 18;
  with GCC 13 nine times at K = 6 and seventy times at K = 8 ([5](#5-speed-and-size)).

## 5. Speed and size

*Measured*, the register form, `-O2 -frounding-math -ffp-contract=off`.

**Speed** (`cpp/bench.cpp -DUG_PRINTED`, throughput, ns per operation; Apple M3 Max, Apple clang
21):

| | add | mul | sqr | add_num | mul_num |
|---|---|---|---|---|---|
| prototype K=4 | 14.2 | 20.8 | 22.0 | 15.0 | 15.7 |
| printed K=4 | 14.4 | 18.2 | 22.9 | 15.6 | 15.4 |
| prototype K=6 | 31.3 | 80.8 | 82.7 | 31.3 | 77.6 |
| printed K=6 | 31.3 | 96.7 | 99.0 | 32.6 | 88.5 |
| prototype K=8 | 56.5 | 214.8 | 223.2 | 57.3 | 208.4 |
| printed K=8 | 57.2 | 256.0 | 270.2 | 59.1 | 238.5 |

On an AMD EPYC 7452 with Clang 18 (SSE2 with FMA; one run, the machine shared, load about 70 of
128 threads, so the times are rough):

| | add | mul | sqr | add_num | mul_num |
|---|---|---|---|---|---|
| prototype K=4 | 30.2 | 42.8 | 49.0 | 31.7 | 39.0 |
| printed K=4 | 28.9 | 48.8 | 46.9 | 30.7 | 43.6 |
| prototype K=6 | 60.3 | 143.8 | 153.9 | 59.2 | 135.2 |
| printed K=6 | 60.5 | 159.6 | 155.4 | 61.3 | 167.3 |
| prototype K=8 | 101.3 | 406.9 | 410.6 | 102.3 | 361.9 |
| printed K=8 | 105.0 | 426.0 | 408.5 | 103.7 | 400.5 |

On the Mac the products at K >= 6 are 14 to 21% slower; on the EPYC `mul` and `mul_num` are 5 to
24% slower at K = 4..8 and the square as fast. On the Mac the arithmetic is the same (at K = 8
`mul` has 87 `fmul`, 189 `fmla`, 1470 `fadd`, 663 `fsub` in both); the printed one has more moves and stack
accesses (`mul` at K = 8: 1745 stack accesses against 1675, 499 moves against 385, 16 more `fneg`).
Variants tried on the printed header (*measured*, the same machine): without the product barrier,
the printed products run at the prototype's speed (K = 8 `mul` 213 ns); with the barrier on the
prototype's products only (the leading one and the middle products of each level), not volatile:
258 ns, no gain; volatile, as the prototype: 238 ns. So the cost is in part the barrier's kind and
place, in part the order in which the printed code computes (each product where first used, the
errors' products computed again and merged by the compiler, the negations on both lanes). Kept: the
barrier on every product, one rule, nothing for the printer to decide; a printer that knows which
products feed a sum (a mark in the description, or the uses traced) is G5's to weigh against this
cost.

**Code size and compile time** (`cpp/run_codesize.sh OUT c++ -DUG_PRINTED
-Iexperiments/upward-generic/printed`; the seven kernels and their cold functions in one object):

| | Apple clang 21, printed | prototype |
|---|---|---|
| compile, K = 3 / 4 / 8 | 0.31 / 0.70 / 1.59 s | 0.31 / 0.68 / 0.80 s |
| `add`, K = 4 / 8 | 812 / 2524 bytes | 768 / 2480 |
| `mul`, K = 4 / 8 | 3420 / 26980 bytes | 3272 / 26756 |
| `sqr`, K = 4 / 8 | 1268 / 9552 bytes | 1132 / 8928 |
| loops, any kernel, K = 3..8 | 0 | 0 |

On an AMD EPYC 7452 (SSE2 with FMA; the machine shared, load 50 to 110 of 128 threads):

| | Clang 18, printed | prototype | GCC 13, printed | prototype |
|---|---|---|---|---|
| compile, K = 4 / 6 / 7 / 8 | 3.3 / 4.4 / 7.9 / 20.6 s | 3.1 / 2.3 / 3.4 / 4.7 s | 4.0 / 26.5 / 74.8 / 509 s | 2.8 / 3.0 / 4.6 / 7.4 s |
| `mul`, K = 4 / 8 | 3915 / 32792 bytes | 3672 / 30382 | 4030 / 35105 | 3651 / 33986 |
| `mul`'s stack accesses, K = 8 | 1659 | 1352 | 2284 | 1977 |
| loops, K = 3..8 | 0 | 0 | one cycle in `mul` at K = 7 (a layout of the case table's tests, as the prototype's at every K) | one cycle in `mul` at every K |

**GCC's compile time.** The runner of the tests (the eight kernels in four policies, at one K)
compiles with Clang 18 in 4 to 33 s from K = 2 to 6 and with GCC 13 in 4 s at K = 2, 28 s at
K = 4, 96 to 120 s at K = 5, 283 to 290 s at K = 6, 975 to 1057 s at K = 7, and more than 55
minutes at K = 8 (stopped unfinished; the same machine, shared; Clang 18: 55 s at K = 7, 110 s
at K = 8). GCC's time goes to its inliner's heuristics and to the walks of its alias analysis
(`-ftime-report` at K = 6: 8.5 s and 6.1 s of 20 s), over functions that are, once the
always-inline calls are expanded, tens of thousands of statements with many copies of arrays and
tuples (the printed code is functional: each list a new `std::array`, each tuple a new struct).
Taking the parameters by `const&` did not help (27 s against 18 s at K = 6, the machine's load
not the same); a fix is G5's (fewer copies in the printed code, or GCC-specific flags on the
template's functions). The tests therefore
run K = 6..8 with `--full` only (`QUICK_K`).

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
  `KAIRN_UPWARD_FORM` chooses (the register form for `double`, the two-number form for `float`).

## 7. What G5 and G6 need

**G5, the public type** (`Interval<T, K>`):

- the dispatch above, and the type's operations as the shipped `upward4.hpp`'s (the rounding scope,
  the constructors, the predicates; the entry points' barriers are printed);
- `float` in the register form: a `RegOps` of floats (two lanes in a 64-bit half of a register, or
  four limbs of a pair per register) is not printed; `NumbersOps<HardArith<float>>` exists and is
  checked (binary32, two-number form);
- the product's soundness is stated, not proved (G1); `upward_mul_num_k` has no statement yet;
  the minimum precision of the product (about 12 bits at K = 8) is within the 24-bit limit;
- a decision on the product barrier ([5](#5-speed-and-size));
- **GCC's compile time, before anything is public**: the seven kernels at K = 8 compile in 1.6 s
  with Apple clang and 21 s with Clang 18, but take GCC 13 509 s (the prototype: 7.4 s)
  ([5](#5-speed-and-size)); a user of `Interval<double, 8>` built with GCC would wait that long per
  translation unit. The printer should emit fewer copies (arrays updated in place where the
  description allows, as the prototype does), or the type should be instantiated in one translation
  unit of the library.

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
  code, costs 14 to 21% at K >= 6 on arm64.
- **GCC 13 compiles the printed template very slowly**, and more so as K grows: nine times the
  prototype's time at K = 6 (26 s against 3 s), 509 s against 7.4 s at K = 8 for the seven kernels,
  where Clang 18 takes 21 s (Apple clang 1.6 s, twice the prototype's). The prototype, written
  with loops updating arrays in place, does not have the problem.
- **A sign change without its barrier.** The first printer put no barrier on `fabs`; the shipped
  `upward_mul_num_4` and the prototype pin |t| (rule U4'). No test can see it (the values are
  the same); reading the shipped kernel did. Now every `fabs` not directly compared is pinned, and
  `test_barriers` checks it.
- **GCC's `-Wignored-attributes`**: `std::array<__m128d, N>` drops the type's `may_alias`
  attribute and GCC warns (an error under the tests' `-Werror`); the prelude silences it for the
  template.
