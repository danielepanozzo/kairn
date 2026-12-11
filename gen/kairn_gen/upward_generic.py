"""The round-up interval of k limbs for every k, printed from one description (step G4 of the
generic-k work; experiments/upward-generic/GENERATOR.md): upward_generic.desc, in the language of
glang.py, printed as the Rocq model (GenDefs.v, the networks recursive in the number of limbs) and as
the C++ template of the kernels for any K (glang_cpp.py), both under experiments/upward-generic/printed/.

Nothing here is part of the library or of `kairn-gen build`: `kairn-gen generic` writes the two
files, `kairn-gen generic --check` compares them with what is committed, and the tests
(gen/tests/test_upward_generic*.py) check the model against the hand-written one and the template
against the listings of upward_k.py at every k through the interpreter.
"""
import os

from . import glang, glang_cpp

HERE = os.path.dirname(os.path.abspath(__file__))
DESCRIPTION = os.path.join(HERE, 'upward_generic.desc')
PRELUDE = os.path.join(HERE, 'upward_generic_prelude.hpp')
OUT_DIR = os.path.join('experiments', 'upward-generic', 'printed')
ROCQ_OUT = os.path.join(OUT_DIR, 'GenDefs.v')
CXX_OUT = os.path.join(OUT_DIR, 'upward_generic_printed.hpp')
SAME_OUT = os.path.join(OUT_DIR, 'GenDefsSame.v')
HAND = 'experiments/upward-generic/rocq/GenDefs.v'
MODULE = 'gen/kairn_gen/upward_generic.py'

# The meaning of the description's operations in Rocq: the section variables of the IEEE model and
# a Notation per operation (glang.OPS; the C++ meaning is glang_cpp.OPS and the prelude's policies).
ROCQ_HEADER = """\
(* The round-up interval of k limbs in the IEEE model, for every k: printed by {module} from
   gen/kairn_gen/upward_generic.desc (do not edit: change the description and run
   python3 gen/kairn-gen generic). The networks and the kernels as Rocq functions recursive in the
   number of limbs (lists of floats), operation for operation those of gen/kairn_gen/upward_k.py;
   each Kernel of the description printed lane by lane (glang.py, "The projection"). The same
   description is printed as the C++ template upward_generic_printed.hpp (glang_cpp.py).

   The operations are those of the generated models (IeeeUpwardOperations.v, IeeeOperations.v):
   add_ru, sub_ru, mul_ru, fma_ru, fms_ru (rounded upward, overflow included), min_nl and max_nl
   (variables with the properties min_nl_ok and max_nl_ok in the proofs), abs, neg, lt, le, eq,
   the constants +0, +inf and Omega (cmax), and selects (if b then x else y). Every definition is
   that of the hand-written model of the probe, experiments/upward-generic/rocq/GenDefs.v (the
   tests compare the two; check_rocq.sh checks them equal by conversion and compiles the proofs on
   this model). *)
From Stdlib Require Import Reals ZArith List Bool.
From Flocq Require Import Core Binary.
From Kairn Require Import IeeeVocabulary.
From Kairn Require IeeeOperations IeeeUpwardOperations.
Import ListNotations.

Section GenDefs.
Variable prec emax : Z.
Context {{prec_gt_0_ : Prec_gt_0 prec}}.
Context {{prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}}.

Notation float := (binary_float prec emax).
Notation nan_of := {{x : float | is_nan prec emax x = true}}.
Variable nan_plus nan_minus nan_mult : float -> float -> nan_of.
Variable nan_fma : float -> float -> float -> nan_of.
Variable nan_opp nan_abs : float -> nan_of.
Variable nan_const : nan_of.
Variable min_nl max_nl : float -> float -> float.
Variable le0 : float -> bool.

Notation add_ru := (IeeeUpwardOperations.add_ru prec emax nan_plus).
Notation sub_ru := (IeeeUpwardOperations.sub_ru prec emax nan_minus).
Notation mul_ru := (IeeeUpwardOperations.mul_ru prec emax nan_mult).
Notation fma_ru := (IeeeUpwardOperations.fma_ru prec emax nan_fma).
Notation fms_ru := (IeeeUpwardOperations.fms_ru prec emax nan_opp nan_fma).
Notation fabs := (IeeeOperations.abs prec emax nan_abs).
Notation fneg := (IeeeOperations.neg prec emax nan_opp).
Notation fle := (IeeeOperations.le prec emax).
Notation flt := (IeeeOperations.lt prec emax).
Notation feq := (IeeeOperations.eq prec emax).
Notation pzero := (IeeeOperations.pzero prec emax).
Notation pinf := (IeeeOperations.pinf prec emax).
Notation cmax := (IeeeUpwardOperations.cmax prec emax).
Notation cnan := (IeeeOperations.cnan prec emax nan_const).
Notation unord := (IeeeUpwardOperations.unord prec emax).

""".format(module=MODULE)

ROCQ_FOOTER = 'End GenDefs.\n'

# The entry points of the template: Kernels<Ops, K>::NAME(arguments) calls the Kernel of the
# description with the inputs pinned and the outputs behind a barrier (rule U4'), as the shipped
# kernels do; neg rounds nothing and has no barrier. (name, Kernel, arguments: 'x', 'y' states,
# 't' a number; whether it rounds.)
ENTRIES = [
    ('add', 'upward_add_k', 'xy', True),
    ('sub', 'upward_sub_k', 'xy', True),
    ('neg', 'upward_neg_k', 'x', False),
    ('add_num', 'upward_add_num_k', 'xt', True),
    ('mul', 'upward_mul_k', 'xy', True),
    ('mul_num', 'upward_mul_num_k', 'xt', True),
    ('sqr', 'upward_sqr_k', 'x', True),
    ('mul_special', 'mul_special_k', 'xy', True),
]


def load():
    with open(DESCRIPTION) as f:
        text = f.read()
    items = glang.parse(text, os.path.relpath(DESCRIPTION, os.path.dirname(os.path.dirname(HERE))))
    return items, glang.check(items)


def rocq_model(items=None, checker=None):
    if items is None:
        items, checker = load()
    proj = glang.project(items, checker)
    lines = glang.print_rocq(proj)
    while lines and lines[-1] == '':
        lines.pop()
    return ROCQ_HEADER + '\n'.join(lines) + '\n\n' + ROCQ_FOOTER


def entry(name, kernel, args, rounds, head='UGP_INLINE'):
    params = {'xy': 'St x, St y', 'x': 'St x', 'xt': 'St x, S t'}[args]
    lines = [f'    static {head} St {name}({params}) {{']
    if rounds:
        lines.append('        ugp::bar<Ops>(x);   // the pin of the inputs')
        if 'y' in args:
            lines.append('        ugp::bar<Ops>(y);')
        if 't' in args:
            lines.append('        Ops::barrier_s(t);')
    if kernel == 'mul_special_k':
        call = 'N::mul_special_k(ugp::nat<K>{}, x[0], y[0])'
    else:
        call = f'N::{kernel}(' + ', '.join({'x': 'x', 'y': 'y', 't': 'Ops::splat(t)'}[a] for a in args) + ')'
    lines.append(f'        St z = {call};')
    if rounds:
        lines.append('        ugp::bar<Ops>(z);')
    lines.append('        return z;')
    lines.append('    }')
    return lines


def flattened(members):
    """The second copy of the networks (NetF): the same bodies, the functions plain inline and the
    cold functions flattening (the prelude's UGP_NET_F and UGP_COLD_F)."""
    out = []
    for line in members:
        if line.startswith('    static UGP_INLINE auto '):
            line = line.replace('static UGP_INLINE auto ', 'static UGP_NET_F auto ', 1)
        elif line.startswith('    static UGP_COLD auto '):
            line = line.replace('static UGP_COLD auto ', 'static UGP_COLD_F auto ', 1)
        out.append(line)
    return out


def cxx_template(items=None, checker=None):
    if items is None:
        items, checker = load()
    with open(PRELUDE) as f:
        prelude = f.read()
    p = glang_cpp.Printer(items, checker)
    members = p.program([k for _, k, _, _ in ENTRIES])
    out = [
        f'// The round-up interval of K limbs for any K >= 2: printed by {MODULE} from',
        '// gen/kairn_gen/upward_generic.desc (do not edit: change the description and run',
        '// python3 gen/kairn-gen generic). An experiment (experiments/upward-generic/GENERATOR.md): not part',
        '// of the library. The same description is printed as the Rocq model GenDefs.v next to this file.',
        '//',
        '// ugp::Kernels<Ops, K>: the kernels on states of K pairs of Ops (ugp::RegOps, one register of',
        '// two doubles; ugp::NumbersOps<A>, two numbers of the arithmetic A), each run under the rounding',
        '// mode upward. ugp::Net<Ops>: every definition of the description that they use, printed by',
        '// glang_cpp.py, every loop expanded at compile time; ugp::NetF<Ops> the same, flattened from',
        '// K = UGP_FLATTEN_FROM with GCC (the prelude, "Inlining").',
        '',
    ]
    out.append(prelude.rstrip('\n'))
    head = ['    using V_ = typename Ops::V;', '    using M_ = typename Ops::M;', '']
    out += ['', 'namespace ugp {', '', 'template <class Ops>', 'struct Net {'] + head + members
    out += ['};', '', '// The same networks, plain inline: flattened into the kernels of KernelsF.',
            'template <class Ops>', 'struct NetF {'] + head + flattened(members)
    out += ['};', '', '// The kernels, every call forced inline.',
            'template <class Ops, int K>', 'struct KernelsI {',
            '    using N = Net<Ops>;', '    using V = typename Ops::V;',
            '    using S = typename Ops::S;', '    using St = std::array<V, K>;', '']
    for e in ENTRIES:
        out += entry(*e)
        out.append('')
    out += ['};', '', '// The kernels that round, each flattening NetF in a function of its own; neg is KernelsI\'s.',
            'template <class Ops, int K>', 'struct KernelsF : KernelsI<Ops, K> {',
            '    using N = NetF<Ops>;', '    using V = typename Ops::V;',
            '    using S = typename Ops::S;', '    using St = std::array<V, K>;', '']
    for e in ENTRIES:
        if e[3]:
            out += entry(*e, head='UGP_ENTRY_F')
            out.append('')
    out += ['};', '', 'template <class Ops, int K>',
            'struct Kernels : std::conditional_t<(K < UGP_FLATTEN_FROM), KernelsI<Ops, K>, KernelsF<Ops, K>> {',
            '    static_assert(K >= 2, "K >= 2");', '};', '',
            '}  // namespace ugp', '',
            '#if defined(__GNUC__) && !defined(__clang__)',
            '#pragma GCC diagnostic pop  // the prelude\'s push', '#endif', '']
    return '\n'.join(out)


def same_as_hand(root, items):
    """GenDefsSame.v: each definition of the printed model that the hand-written one has, equal to it
    by conversion (Rocq checks it: printed/check_rocq.sh)."""
    with open(os.path.join(root, HAND)) as f:
        hand = {d.name for _, d in glang.definitions(glang.parse(f.read(), HAND, lenient=True))
                if isinstance(d, glang.Decl)}
    names = [it.name for it in items if isinstance(it, glang.Decl) and it.name in hand]
    lines = [f'(* Printed by {MODULE}: each definition of the printed model',
             '   GenDefs.v (UGP, this directory) that the hand-written model of the probe has',
             f'   ({HAND}, UG) is that one, by conversion. Checked by',
             '   check_rocq.sh. *)',
             'Require UG.GenDefs UGP.GenDefs.', '']
    for n in names:
        lines.append(f'Lemma same_{n.replace(chr(39), "_")} : @UGP.GenDefs.{n} = @UG.GenDefs.{n}.')
        lines.append('Proof. reflexivity. Qed.')
    return '\n'.join(lines) + '\n'


def outputs(root):
    """{relative path: text} of the printed files."""
    items, checker = load()
    return {ROCQ_OUT: rocq_model(items, checker), CXX_OUT: cxx_template(items, checker),
            SAME_OUT: same_as_hand(root, items)}
