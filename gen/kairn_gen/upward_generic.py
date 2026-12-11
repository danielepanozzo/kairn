"""The round-up interval of k limbs for every k, printed from one description (steps G4 to G7a of the
generic-k work; docs/developer/design/upward-k.md, "Any number of limbs";
experiments/upward-generic/GENERATOR.md): upward_generic.desc, in the language of glang.py, printed
as the C++ template of the kernels for any K, include/kairn/gen/upward_generic.hpp
(upward_generic_cpp.py, glang_cpp.py), and as the Rocq model the generic proofs are about, with the
statements, the audit and the claims (upward_generic_proofs.py: proofs/gen/UpwardKModel.v ...).
`kairn-gen build` writes them all and `kairn-gen check` compares them.

This module reads the description (load) and names the template's entry points (ENTRIES).
`kairn-gen generic` writes the template alone (outputs), `kairn-gen generic --check` compares it with
what is committed; the tests (gen/tests/test_upward_generic*.py) check the template against the
listings of upward_k.py at every k through the interpreter.
"""
import os

from . import glang

HERE = os.path.dirname(os.path.abspath(__file__))
DESCRIPTION = os.path.join(HERE, 'upward_generic.desc')
PRELUDE = os.path.join(HERE, 'upward_generic_prelude.hpp')
CXX_OUT = 'include/kairn/gen/upward_generic.hpp'
MODULE = 'gen/kairn_gen/upward_generic.py'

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


def outputs(root):
    """{relative path: text} of the C++ template (the file `kairn-gen build` writes too)."""
    from . import upward_generic_cpp   # it reads this module
    return {CXX_OUT: upward_generic_cpp.header()}
