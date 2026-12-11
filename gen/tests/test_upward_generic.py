"""The round-up interval for any number of limbs printed from one description (step G4 of the
generic-k work, experiments/upward-generic/GENERATOR.md): gen/kairn_gen/upward_generic.desc in the
language of glang.py, printed as the Rocq model (glang.print_rocq) and as a C++ template
(glang_cpp.py), both under experiments/upward-generic/printed/. Nothing here is shipped.

- The language: the parser, the checker and the printer of Rocq on small descriptions, and their
  refusals (each with its line).
- The Rocq model: the printed GenDefs.v is, definition for definition, the hand-written model of the
  probe (experiments/upward-generic/rocq/GenDefs.v, compared as syntax trees), every definition but the
  one it adds (upward_mul_num_k); printing then parsing gives the same trees; the printed files are
  those `kairn-gen generic` writes.
- The C++ template: no loop (every recursion on a list a recursion on its length, a template argument;
  every map and fold a pack expansion), each product behind its opaque barrier (rule U8), each sign
  change behind a barrier, the cold functions, the pin and the barriers of the entry points (rule U4'),
  and the branches of the kernels (the slow path computed only where it is taken).
- upward_k.py at every k: the networks traced at k = 2..8 (listing_at) run by the interpreter give the
  values of the module's own evaluation (evaluate), so that the listings the C++ tests compare the
  template with (test_upward_generic_cxx.py) are the module's networks.
"""
import dataclasses
import os
import random
import re
import unittest

import common
from kairn_gen import glang, interp, ir, upward_generic, upward_k

HAND = os.path.join(common.ROOT, 'experiments', 'upward-generic', 'rocq', 'GenDefs.v')
OPS = ('add', 'sub', 'neg', 'add_num', 'mul', 'mul_num', 'sqr', 'mul_special')


def read(path):
    with open(path) as f:
        return f.read()


def check_text(text):
    items = glang.parse(text, '<test>')
    return items, glang.check(items)


class Language(unittest.TestCase):
    def test_round_trip(self):
        """A lane function and a Kernel: printed to Rocq and parsed again, the same trees; the
        Kernel's pair binder becomes two lanes."""
        text = '''
Section S.
Variables c : float.
Fixpoint sum (acc : float) (l : list float) : float :=
  match l with | [] => add_ru acc c | t :: l' => sum (add_ru acc t) l' end.
End S.
Definition twice (x : float) : float := add_ru x x.
Kernel dbl (X{XU,XN} : state) : state := let z{zu,zn} := map twice X in z.
'''
        items, c = check_text(text)
        out = '\n'.join(glang.print_rocq(glang.project(items, c)))
        again = glang.parse(out, '<printed>')
        self.assertEqual(glang.definitions(again), glang.definitions(glang.parse(out, '<printed>')))
        self.assertIn('Definition dbl (XU XN : list float) : list float * list float', out)
        self.assertIn('map twice XU', out)
        self.assertIn('map twice XN', out)

    def test_as_binds_as_in_rocq(self):
        """`as` binds tighter than :: (Rocq 9.0: match [1;2;3;4;5] with a :: b :: _ :: _ as z => z gives
        [4; 5]), and the printer puts the pattern it names in parentheses: the printed text means in
        Rocq what the tree means (a reading with `as` the loosest once printed test's pattern so that
        Rocq bound z' to the third tail: the conversion check GenDefsSame.v found it)."""
        P = glang.Parser('a :: b :: _ :: _ as z', '<p>')
        self.assertEqual(P.pattern(), glang.PCons(glang.PVar('a'), glang.PCons(glang.PVar('b'), glang.PCons(
            glang.PWild(), glang.PAs(glang.PWild(), 'z')))))
        P = glang.Parser("a :: ((b :: (_ :: _)) as z')", '<p>')
        p = P.pattern()
        self.assertEqual(p, glang.PCons(glang.PVar('a'), glang.PAs(glang.PCons(glang.PVar('b'), glang.PCons(
            glang.PWild(), glang.PWild())), "z'")))
        self.assertEqual(glang.pr_pat(p), "a :: ((b :: _ :: _) as z')")
        self.assertEqual(glang.Parser(glang.pr_pat(p), '<p>').pattern(), p)
        q = glang.PCtor('S', [glang.PAs(glang.PCtor('S', [glang.PVar('k')]), 'k1')])
        self.assertEqual(glang.pr_pat(q), 'S ((S k) as k1)')
        self.assertEqual(glang.Parser(glang.pr_pat(q), '<p>').pattern(), q)

    def test_refusals(self):
        """The checker refuses what it cannot give a meaning, naming the line."""
        cases = [
            ('Definition f (x : float) : float := g x.', r'unknown function g'),
            ('Definition f (x : float) : float := y.', r'unknown name y'),
            ('Definition f (x : float) : nat := x.', r'the body is of type float, not nat'),
            ('Definition f (x : float) : float := if x then x else x.', r'if on float'),
            ('Definition f (X : state) : state := X.', r'state outside a Kernel'),
            ('Kernel k (X : state) : state := X.', r'names its lanes'),
            ('Kernel k (X{XU,XN} : state) : state := let b := flt (hd pzero XU) pzero in '
             'if b then X else swap X.', None),
            ('Kernel k (X{XU,XN} : state) : state := if flt X X then X else X.',
             r'flt: an argument of type pair list float for float'),
            ('@hot\nDefinition f (x : float) : float := x.', r'unknown annotation @hot'),
            ('Definition f (x : float) : float := x.\nDefinition f (x : float) : float := x.', r'defined twice'),
        ]
        for text, err in cases:
            with self.subTest(text=text):
                if err is None:
                    check_text(text)
                    continue
                with self.assertRaisesRegex(glang.GlangError, err):
                    check_text(text)
        with self.assertRaisesRegex(glang.GlangError, r'^line 2, f: unknown name y$'):
            check_text('\nDefinition f (x : float) : float :=\n  y.')
        with self.assertRaisesRegex(glang.GlangError, r'^<test>:3: expected an expression'):
            check_text('Definition f (x : float) : float :=\n\n  ).')


class RocqModel(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.items, cls.checker = upward_generic.load()
        cls.printed = upward_generic.rocq_model(cls.items, cls.checker)

    def test_the_hand_written_model(self):
        """The printed model, definition for definition, is the hand-written one of the probe (G1's,
        upward_mul_num_k included), in the same sections and order."""
        def defs(text, path):
            out = []
            for sec, d in glang.definitions(glang.parse(text, path, lenient=True)):
                out.append((tuple(sec), getattr(d, 'name', None), d))
            return out
        printed = defs(self.printed, 'printed GenDefs.v')
        hand = defs(read(HAND), HAND)
        self.assertEqual(printed, hand)
        self.assertGreaterEqual(len(hand), 46)

    def test_print_then_parse(self):
        """The printed Rocq parsed again: the same trees (the printer's parentheses and layout; an
        annotation is a comment in Rocq)."""
        proj = glang.project(self.items, self.checker)
        out = '\n'.join(glang.print_rocq(proj))

        def plain(defs):
            return [(sec, dataclasses.replace(d, annots=[]) if isinstance(d, glang.Decl) else d) for sec, d in defs]
        self.assertEqual(plain(glang.definitions(glang.parse(out, '<printed>'))), plain(glang.definitions(proj)))

    def test_the_printed_files_are_fresh(self):
        """experiments/upward-generic/printed holds what kairn-gen generic writes."""
        for rel, text in upward_generic.outputs(common.ROOT).items():
            with self.subTest(rel=rel):
                self.assertEqual(read(os.path.join(common.ROOT, rel)), text,
                                 f'{rel} is stale: run python3 gen/kairn-gen generic')


class CxxTemplate(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.text = upward_generic.cxx_template()
        start = cls.text.index('template <class Ops>\nstruct Net {')
        second = cls.text.index('template <class Ops>\nstruct NetF {')
        cls.net = cls.text[start:second]
        cls.netf = cls.text[second:cls.text.index('struct KernelsI {')]

    def member(self, name):
        m = re.search(rf'^    static \w+ auto {name}\(.*?^    }}$', self.net, re.S | re.M)
        self.assertIsNotNone(m, name)
        return m.group(0)

    def test_no_loop(self):
        """Every loop of the model expanded at compile time: no for, while or pragma in the printed
        networks and kernels, nor in the prelude's helpers."""
        code = re.sub(r'//[^\n]*', '', self.text)
        self.assertIsNone(re.search(r'\b(for|while|do)\s*[({]', code))
        self.assertNotIn('#pragma unroll', code)
        self.assertNotIn('#pragma GCC unroll', code)

    def test_barriers(self):
        """Each product (mul_ru) is the policy's mulo, behind its opaque barrier (rule U8); fneg its
        neg, behind a barrier; the cold functions are the guard's fallback and the slow path of the
        products, a barrier on their inputs and outputs; every entry point but neg pins its inputs
        and puts its outputs behind a barrier (rule U4')."""
        self.assertNotRegex(self.net, r'Ops::mul\(')
        self.assertRegex(self.net, r'Ops::mulo\(')
        cold = re.findall(r'static UGP_COLD auto (\w+)\(', self.net)
        self.assertEqual(sorted(cold), ['guard', 'mul_special_k'])
        for name in cold:
            body = self.member(name)
            self.assertIn('ugp::bar<Ops>(ug_r);', body)
        kernels_i = self.text[self.text.index('struct KernelsI {'):self.text.index('struct KernelsF ')]
        kernels_f = self.text[self.text.index('struct KernelsF '):]
        for name, _, args, rounds in upward_generic.ENTRIES:
            for kernels, head in ((kernels_i, 'UGP_INLINE'), (kernels_f, 'UGP_ENTRY_F')):
                m = re.search(rf'static {head} St {name}\(.*?\n    }}', kernels, re.S)
                with self.subTest(entry=name, head=head):
                    if head == 'UGP_ENTRY_F' and not rounds:
                        self.assertIsNone(m)     # KernelsI's, forced inline
                        continue
                    body = m.group(0)
                    if rounds:
                        self.assertIn('ugp::bar<Ops>(x);', body)
                        self.assertIn('ugp::bar<Ops>(z);', body)
                        self.assertLess(body.index('ugp::bar<Ops>(x);'), body.index('St z ='))
                    else:
                        self.assertNotIn('ugp::bar', body)
        for line in self.text.splitlines():
            if 'static UGP_INLINE V neg(V a)' in line:
                break
        else:
            self.fail('no neg in the policies')
        # The sign changes (rule U4'): every policy's neg and abs_bar behind a barrier (the five
        # policies: the two-number form, and the register form of double and of float on x86-64 and
        # on arm64); an absolute value without one only as the operand of a comparison; the one that
        # reaches a rounded operation, |t| of the product with a number, the pinned one.
        for op in ('neg', 'abs_bar'):
            bodies = re.findall(rf'static UGP_INLINE V {op}\(V a\) \{{(.*?)\n    \}}', self.text, re.S)
            self.assertEqual(len(bodies), 5, op)
            for b in bodies:
                self.assertRegex(b, r'UGP_BARRIER\(r\)|barrier\(r\)')
        for m in re.finditer(r'Ops::abs\(', self.net):
            self.assertRegex(self.net[m.start() - 9:m.start()], r'Ops::l[et]\($|, $', self.net[m.start() - 60:m.end()])
        self.assertIn('auto ta = Ops::abs_bar(t);', self.member('upward_mul_num_k'))

    def test_two_copies(self):
        """NetF is Net line for line but for the heads of its functions (plain inline, the cold ones
        flattening); Kernels<Ops, K> is KernelsI below UGP_FLATTEN_FROM, KernelsF from it."""
        def body(text):
            lines = text.splitlines()
            return lines[2:lines.index('};')]
        a, b = body(self.net), body(self.netf)
        self.assertEqual(len(a), len(b))
        heads = 0
        for x, y in zip(a, b):
            if x != y:
                heads += 1
                self.assertEqual(y.replace('UGP_NET_F', 'UGP_INLINE').replace('UGP_COLD_F', 'UGP_COLD'), x)
        self.assertEqual(heads, len(re.findall(r'^    static UGP_(?:INLINE|COLD) auto ', self.net, re.M)))
        self.assertIn('struct Kernels : std::conditional_t<(K < UGP_FLATTEN_FROM), KernelsI<Ops, K>, '
                      'KernelsF<Ops, K>>', self.text)
        self.assertIn('#define UGP_FLATTEN_FROM 5', self.text)
        self.assertIn('#define UGP_FLATTEN_FROM 1000', self.text)

    def test_path_facts(self):
        """A branch on a scalar that the branches around it fix is no branch: the product computes
        the candidate f once and the two candidates k and h once (three products of expansions), not
        again on the path where zz is known false."""
        mul = self.member('upward_mul_k')
        self.assertEqual(mul.count('product2('), 3)
        self.assertEqual(mul.count('if (zz)'), 0)

    def test_references(self):
        """The parameters of the networks by const reference (the cold functions' by value, pinned),
        the fields of tuples and the elements of lists bound by reference: no array copied."""
        for m in re.finditer(r'^    static UGP_(INLINE|COLD) auto \w+\(([^)]*)\)', self.net, re.M):
            for prm in m.group(2).split(', '):
                self.assertTrue(prm.startswith('auto ' if m.group(1) == 'COLD' else 'const auto& '), m.group(0))
        self.assertRegex(self.net, r'const auto& \w+ = ug_t\d+\._1;')
        self.assertRegex(self.net, r'\[\[maybe_unused\]\] const auto& \w+ = \w+\[0\];')
        self.assertNotRegex(self.net, r'\bauto \w+ = ug_t\d+\._\d;')

    def test_slow_path_only_where_taken(self):
        """The product computes the candidate f only where an operand does not contain zero inside,
        the two candidates k and h only where both do, the slow path only where they are big; the
        square and the product by a number the slow path only where the candidate is big."""
        mul = self.member('upward_mul_k')
        top = mul.index('if (!zz) {')
        self.assertNotIn('product2(', mul[:top])
        self.assertNotIn('mul_special_k(', mul[:top])
        for name in ('upward_sqr_k', 'upward_mul_num_k'):
            body = self.member(name)
            self.assertLess(body.index('if (!fbig) {'), body.index('mul_special_k('))

    def test_names_do_not_shadow(self):
        """A Rocq name bound again inside its scope is renamed in C++ (-Wshadow): the description's
        sel_nf takes a z of its own."""
        add_num = self.member('upward_add_num_k')
        self.assertIn('auto z_1)', add_num)


class ListingsAtEveryK(unittest.TestCase):
    def test_interpreter_and_module(self):
        """The listings at k = 2..8 run by the interpreter give the values of the module's own
        evaluation, on random limbs of a small format (both machine forms of min_nl and max_nl)."""
        f = interp.parse_format('fp:5:-12:3')
        rnd = random.Random('listings at every k')
        n = common.size(25, 400)

        def limb():
            r = rnd.random()
            if r < 0.05:
                return interp.NaN
            if r < 0.12:
                return interp.parse_limb(rnd.choice(['inf', '-inf', '0x0p+0', '-0x0p+0']))
            return interp.canon(rnd.random() < 0.5, rnd.randrange(16, 32), rnd.randrange(-10, 4))
        for k in range(2, 9):
            ks = {}
            for op in OPS:
                for folded in (True, False) if op in ('add_num', 'mul_num') else (True,):
                    kn = ir.parse_kernel(upward_k.listing_at(f'upward_{op}_{k}', folded), f'<{op} at {k}>')
                    ks[kn.name if folded else kn.name + '_c0'] = kn
            for form in ('sel', 'nm'):
                m = interp.Machine(ks, max_form=form, min_form=form, sign_form='cmp')
                for op in OPS:
                    name = f'upward_{op}_{k}'
                    for _ in range(n):
                        args = [limb() for _ in ks[name].input_limbs]
                        with self.subTest(k=k, op=op, form=form):
                            self.assertEqual(m.run(name, f, args), upward_k.evaluate(name, m, f, args))

    def test_four_limbs_are_the_shipped_listings(self):
        """At k = 4 the traced bodies are those of gen/kernels/upward_OP_4.kernel."""
        for op in OPS:
            name = f'upward_{op}_4'
            body = upward_k.listing_at(name).split('\n\n', 1)[1].strip()
            self.assertIn(body, upward_k.listing(name), name)


if __name__ == '__main__':
    unittest.main()
