"""The round-up interval for any number of limbs printed from one description
(docs/developer/design/upward-k.md, "Any number of limbs", experiments/upward-generic/GENERATOR.md):
gen/kairn_gen/upward_generic.desc in the language of glang.py, printed as the Rocq model
proofs/gen/UpwardKModel.v with its statements, audit and claims (upward_generic_proofs.py, written by
kairn-gen build) and as the C++ kernels of include/kairn/gen/upward_generic.hpp (glang_cpp.py,
upward_generic_cpp.py), which kairn/upward_k.hpp ships.

- The language: the parser, the checker and the printer of Rocq on small descriptions, and their
  refusals (each with its line).
- The Rocq model: printing then parsing gives the same trees; the printed template is the one
  `kairn-gen generic` and `kairn-gen build` write.
- The proof files: a statement for every kernel of the template's entries but the slow path, each
  with the variables its kernel takes in the model; the audit checks exactly THEOREMS, at both
  formats, and the products at the tested k and at binary32's largest k (the one the hand-written
  negative control proofs/audit/UpwardKBoundary.v pairs with the next, refused); the claims and
  proved/max_k agree.
- The C++ kernels: no loop (every recursion on a list a recursion on its length, a template argument;
  every map and fold a pack expansion), each product behind its opaque barrier (rule U8), each sign
  change behind a barrier, the cold functions, the pin and the barriers of the entry points (rule U4'),
  and the branches of the kernels (the slow path computed only where it is taken); the statuses
  (namespace bounds) those of upward_generic_proofs.py; the stored results of the self-check.
- upward_k.py at every k: the networks traced at k = 2..8 (listing_at) run by the interpreter give the
  values of the module's own evaluation (evaluate), so that the listings the C++ tests compare the
  template with (test_upward_generic_cxx.py) are the module's networks.
"""
import dataclasses
import json
import os
import random
import re
import unittest

import common
from kairn_gen import glang, interp, ir, upward_generic, upward_generic_cpp, upward_generic_proofs, upward_k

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
        cls.printed = upward_generic_proofs.model(cls.items, cls.checker)

    def test_the_model_file(self):
        """proofs/gen/UpwardKModel.v is the projection, parsed back with its header skipped, every
        definition in the order of the description."""
        printed = glang.definitions(glang.parse(self.printed, 'UpwardKModel.v', lenient=True))
        proj = glang.definitions(glang.project(self.items, self.checker))
        self.assertEqual([getattr(d, 'name', None) for _, d in printed],
                         [getattr(d, 'name', None) for _, d in proj])
        self.assertGreaterEqual(len(printed), 46)
        self.assertTrue(self.printed.startswith(upward_generic_proofs.HEADER + '\n'))

    def test_print_then_parse(self):
        """The printed Rocq parsed again: the same trees (the printer's parentheses and layout; an
        annotation is a comment in Rocq)."""
        proj = glang.project(self.items, self.checker)
        out = '\n'.join(glang.print_rocq(proj))

        def plain(defs):
            return [(sec, dataclasses.replace(d, annots=[]) if isinstance(d, glang.Decl) else d) for sec, d in defs]
        self.assertEqual(plain(glang.definitions(glang.parse(out, '<printed>'))), plain(glang.definitions(proj)))

    def test_the_printed_files_are_fresh(self):
        """include/kairn/gen/upward_generic.hpp holds what kairn-gen generic writes (the template; the
        Rocq files are kairn-gen build's, which test_check.py compares)."""
        for rel, text in upward_generic.outputs(common.ROOT).items():
            with self.subTest(rel=rel):
                self.assertEqual(read(os.path.join(common.ROOT, rel)), text,
                                 f'{rel} is stale: run python3 gen/kairn-gen generic')


class CxxTemplate(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.header = upward_generic_cpp.header()
        # The prelude, the policies and the kernels, without the statuses and the self-check.
        cls.text = cls.header[:cls.header.index('namespace kairn::gen::upward_generic::bounds {')]
        start = cls.text.index('template <class Ops>\nstruct Net {')
        second = cls.text.index('template <class Ops>\nstruct NetF {')
        cls.net = cls.text[start:second]
        cls.netf = cls.text[second:cls.text.index('struct KernelsI {')]

    def member(self, name):
        m = re.search(rf'^    static \w+ auto {name}\(.*?^    }}$', self.net, re.S | re.M)
        self.assertIsNotNone(m, name)
        return m.group(0)

    def test_the_header_is_fresh(self):
        """include/kairn/gen/upward_generic.hpp holds what kairn-gen build writes (also kairn-gen
        check's)."""
        self.assertEqual(read(os.path.join(common.ROOT, upward_generic_cpp.PATH)), self.header,
                         f'{upward_generic_cpp.PATH} is stale: run python3 gen/kairn-gen build')

    def test_no_loop(self):
        """Every loop of the model expanded at compile time: no for, while or pragma in the printed
        networks and kernels, nor in the prelude's helpers."""
        code = re.sub(r'//[^\n]*', '', self.text)
        self.assertIsNone(re.search(r'\b(for|while|do)\s*[({]', code))
        self.assertNotIn('#pragma unroll', code)
        self.assertNotIn('#pragma GCC unroll', code)

    def test_linkage(self):
        """Everything that computes in an unnamed namespace (internal linkage, rule U3 of the
        shipped kernels), and no name of the experiment left."""
        self.assertNotIn('ugp', self.header)
        self.assertNotIn('UGP_', self.header)
        outside, anonymous = set(), False
        for line in self.text.splitlines():
            if line == 'namespace {':
                anonymous = True
            elif line == '}  // namespace':
                anonymous = False
            elif not anonymous:
                m = re.match(r'(?:struct|class|using|inline \w+|static \w+) (\w+)', line)
                if m:
                    outside.add(m.group(1))
        self.assertEqual(outside, {'Two', 'Mask2', 'pair'})

    def test_statuses(self):
        """The struct of each kernel in namespace bounds says what upward_generic_proofs.py says: the
        sums at every K >= 2, the products at K >= 3 under 4 (K - 1)^2 <= 2^p; max_limbs the products'
        largest K."""
        b = self.header[self.header.index('namespace kairn::gen::upward_generic::bounds {'):]
        for op, kernel in upward_generic_proofs.ENTRIES.items():
            if kernel == 'mul_special_k':
                continue
            for ctype, prec in upward_generic_cpp.PRECISION.items():
                with self.subTest(op=op, ctype=ctype):
                    m = re.search(rf'struct {kernel}<{ctype}, K> {{\n    static constexpr bool proved = (.*?);\n', b)
                    self.assertIsNotNone(m)
                    cond = m.group(1).replace('&&', 'and')
                    for k in (2, 3, 4, 5, 8, 16, 2048, 2049, 2050, 47453133, 47453134):
                        self.assertEqual(eval(cond, {'K': k}), upward_generic_proofs.proved(kernel, k, prec), k)
        for fmt, prec in upward_generic_cpp.PRECISION.items():
            m = upward_generic_proofs.max_k('upward_mul_k', prec)
            self.assertIn(str(m), b, fmt)
            self.assertTrue(upward_generic_proofs.proved('upward_mul_k', m, prec))
            self.assertFalse(upward_generic_proofs.proved('upward_mul_k', m + 1, prec))
            self.assertFalse(upward_generic_proofs.proved('upward_mul_k', 2, prec))
            self.assertTrue(upward_generic_proofs.proved('upward_add_k', 2, prec))
            self.assertTrue(upward_generic_proofs.proved('upward_add_k', 10 ** 9, prec))

    def test_selftest(self):
        """The stored results: each kernel at K = 3 and 5, for double and float, read through volatile
        objects (through entry points never inlined) and written as literals."""
        s = self.header[self.header.index('namespace kairn::gen::upward_generic::selftest {'):]
        for op, _, _, _ in upward_generic_cpp.KERNELS:
            for k in upward_generic_cpp.SELFTEST_K:
                for ctype in ('double', 'float'):
                    with self.subTest(op=op, k=k, ctype=ctype):
                        self.assertIn(f'inline const char* upward_{op}_k{k}_{ctype}() noexcept', s)
                        self.assertIn(f'inline const char* upward_{op}_k{k}_{ctype}_literal() noexcept', s)
        self.assertIn('run_volatile_k()', s)
        self.assertIn('run_literal_k()', s)

    def test_barriers(self):
        """Each product (mul_ru) is the policy's mulo, behind its opaque barrier (rule U8); fneg its
        neg, behind a barrier; the cold functions are the guard's fallback and the slow path of the
        products, a barrier on their inputs and outputs; every entry point but neg pins its inputs
        and puts its outputs behind a barrier (rule U4')."""
        self.assertNotRegex(self.net, r'Ops::mul\(')
        self.assertRegex(self.net, r'Ops::mulo\(')
        cold = re.findall(r'static KAIRN_DETAIL_UG_COLD auto (\w+)\(', self.net)
        self.assertEqual(sorted(cold), ['guard', 'mul_special_k'])
        for name in cold:
            body = self.member(name)
            self.assertIn('upward_generic::bar<Ops>(ug_r);', body)
        kernels_i = self.text[self.text.index('struct KernelsI {'):self.text.index('struct KernelsF ')]
        kernels_f = self.text[self.text.index('struct KernelsF '):self.text.index('struct Kernels :')]
        for name, _, args, rounds in upward_generic_cpp.ENTRIES:
            for kernels, head in ((kernels_i, 'KAIRN_DETAIL_UG_INLINE'), (kernels_f, 'KAIRN_DETAIL_UG_ENTRY_F')):
                m = re.search(rf'static {head} St {name}\(.*?\n    }}', kernels, re.S)
                with self.subTest(entry=name, head=head):
                    if head == 'KAIRN_DETAIL_UG_ENTRY_F' and not rounds:
                        self.assertIsNone(m)     # KernelsI's, forced inline
                        continue
                    body = m.group(0)
                    if rounds:
                        self.assertIn('upward_generic::bar<Ops>(x);', body)
                        self.assertIn('upward_generic::bar<Ops>(z);', body)
                        self.assertLess(body.index('upward_generic::bar<Ops>(x);'), body.index('St z ='))
                    else:
                        self.assertNotIn('upward_generic::bar', body)
        for line in self.text.splitlines():
            if 'static KAIRN_DETAIL_UG_INLINE V neg(V a)' in line:
                break
        else:
            self.fail('no neg in the policies')
        # The sign changes (rule U4'): every policy's neg and abs_bar behind a barrier (the five
        # policies: the two-number form, and the register form of double and of float on x86-64 and
        # on arm64); an absolute value without one only as the operand of a comparison; the one that
        # reaches a rounded operation, |t| of the product with a number, the pinned one.
        for op in ('neg', 'abs_bar'):
            bodies = re.findall(rf'static KAIRN_DETAIL_UG_INLINE V {op}\(V a\) \{{(.*?)\n    \}}', self.text, re.S)
            self.assertEqual(len(bodies), 5, op)
            for b in bodies:
                self.assertRegex(b, r'KAIRN_DETAIL_UPWARD_BARRIER\(r\)|barrier\(r\)')
        for m in re.finditer(r'Ops::abs\(', self.net):
            self.assertRegex(self.net[m.start() - 9:m.start()], r'Ops::l[et]\($|, $', self.net[m.start() - 60:m.end()])
        self.assertIn('auto ta = Ops::abs_bar(t);', self.member('upward_mul_num_k'))

    def test_two_copies(self):
        """NetF is Net line for line but for the heads of its functions (plain inline, the cold ones
        flattening); Kernels<Ops, K> is KernelsI below KAIRN_UPWARD_FLATTEN_FROM, KernelsF from it."""
        def body(text):
            lines = text.splitlines()
            return lines[2:lines.index('};')]
        a, b = body(self.net), body(self.netf)
        self.assertEqual(len(a), len(b))
        heads = 0
        for x, y in zip(a, b):
            if x != y:
                heads += 1
                self.assertEqual(y.replace('KAIRN_DETAIL_UG_NET_F', 'KAIRN_DETAIL_UG_INLINE')
                                  .replace('KAIRN_DETAIL_UG_COLD_F', 'KAIRN_DETAIL_UG_COLD'), x)
        self.assertEqual(heads, len(re.findall(r'^    static KAIRN_DETAIL_UG_(?:INLINE|COLD) auto ', self.net, re.M)))
        self.assertIn('struct Kernels : std::conditional_t<(K < KAIRN_UPWARD_FLATTEN_FROM), KernelsI<Ops, K>, '
                      'KernelsF<Ops, K>>', self.text)
        self.assertIn('#define KAIRN_UPWARD_FLATTEN_FROM 5', self.text)
        self.assertIn('#define KAIRN_UPWARD_FLATTEN_FROM 1000', self.text)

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
        for m in re.finditer(r'^    static KAIRN_DETAIL_UG_(INLINE|COLD) auto \w+\(([^)]*)\)', self.net, re.M):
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


class ProofFiles(unittest.TestCase):
    """proofs/gen/UpwardKStatements.v, UpwardKAudit.v and gen/claims_upward_k.json."""

    @classmethod
    def setUpClass(cls):
        cls.files = upward_generic_proofs.outputs()
        cls.statements = cls.files[upward_generic_proofs.STATEMENTS_PATH]
        cls.audit = cls.files[upward_generic_proofs.AUDIT_PATH]
        cls.claims = json.loads(cls.files[upward_generic_proofs.CLAIMS_PATH])
        cls.vars = upward_generic_proofs.variables()

    def test_a_statement_per_entry(self):
        """Every entry of the template has a statement, but the slow path mul_special, whose reason
        the claims give; each statement applies its kernel to the variables the model gives it."""
        P = upward_generic_proofs
        entries = {k for _, k, _, _ in upward_generic.ENTRIES}
        self.assertEqual(set(P.THEOREMS) | set(P.WITHOUT_STATEMENT), entries)
        self.assertEqual(set(P.THEOREMS) & set(P.WITHOUT_STATEMENT), set())
        for name in P.THEOREMS:
            with self.subTest(name=name):
                self.assertEqual(self.statements.count(f'Definition {name}_spec : Prop :='), 1)
                body = self.statements.split(f'Definition {name}_spec : Prop :=')[1].split('\n\n')[0]
                call = re.search(rf"UpwardKModel\.{name} prec emax (.*?) in\n", body, re.S).group(1).split()
                self.assertEqual(tuple(call[:len(self.vars[name])]), self.vars[name])
        self.assertNotIn('mul_special_k_spec', self.statements)
        self.assertEqual([k['name'] for k in self.claims['without_statement']], ['mul_special_k'])

    def test_the_variables(self):
        """The variables of the kernels, as the hand-written statements of the probe bound them."""
        v = self.vars
        nans = ('nan_plus', 'nan_minus', 'nan_mult', 'nan_fma', 'nan_opp', 'nan_abs', 'nan_const')
        self.assertEqual(v['upward_add_k'], ('nan_plus', 'nan_minus', 'nan_abs', 'min_nl', 'max_nl'))
        self.assertEqual(v['upward_sub_k'], v['upward_add_k'])
        self.assertEqual(v['upward_neg_k'], ())
        self.assertEqual(v['upward_add_num_k'],
                         ('nan_plus', 'nan_minus', 'nan_opp', 'nan_abs', 'min_nl', 'max_nl'))
        self.assertEqual(v['upward_mul_k'], nans + ('min_nl', 'max_nl', 'le0'))
        self.assertEqual(v['upward_sqr_k'], v['upward_mul_k'])
        self.assertEqual(v['upward_mul_num_k'], nans + ('min_nl', 'max_nl'))

    def test_the_conditions(self):
        """The sums and the negation for k >= 2, the products for k >= 3 under the precision
        condition: in each statement, as the claims say."""
        for c in upward_generic_proofs.CLAIMS:
            with self.subTest(name=c.name):
                body = self.statements.split(f'Definition {c.name}_spec : Prop :=')[1].split('\n\n')[0]
                self.assertIn(f'({c.min_k} <= k)%nat ->', body)
                self.assertEqual(upward_generic_proofs.PRECISION_ROCQ in body, c.precision)
                self.assertEqual(c.precision, c.op in ('*', 'sqr'))

    def test_the_audit(self):
        """The audit checks exactly the theorems of THEOREMS against their statements, each at both
        formats; each product at the tested k at both formats and at 2049 at binary32 only."""
        P = upward_generic_proofs
        audited = re.findall(r'^Definition (\w+)_audit : (\w+)_spec :=\s+(\S+)\.$', self.audit, re.M)
        self.assertEqual(len(audited), len(P.THEOREMS))
        for name, spec, thm in audited:
            self.assertEqual(name, spec)
            path, t = P.THEOREMS[name].split()
            self.assertEqual(thm, f'{os.path.basename(path)[:-2]}.{t}')
            self.assertIn(f'Print Assumptions {thm}.', self.audit)
        defined = re.findall(r'^Definition (\w+) :=', self.audit, re.M)
        printed = re.findall(r'^Print Assumptions (\w+)\.$', self.audit, re.M)
        self.assertEqual(defined, printed)
        want = []
        for c in P.CLAIMS:
            want += [f'{c.name}_binary64', f'{c.name}_binary32']
            if c.precision:
                want += [f'{c.name}_binary64_{k}' for k in P.TESTED_K]
                want += [f'{c.name}_binary32_{k}' for k in P.TESTED_K + (2049,)]
        self.assertEqual(defined, want)
        self.assertNotRegex(self.audit, r'\b(Admitted|admit|Axiom|Parameter)\b')

    def test_the_negative_control(self):
        """proofs/audit/UpwardKBoundary.v: the audit's instance at k = 2049, binary32, word for word,
        and under Fail the same at k = 2050."""
        P = upward_generic_proofs
        c = P.claim('mul')
        text = read(os.path.join(common.ROOT, 'proofs', 'audit', 'UpwardKBoundary.v'))
        at = {k: '\n'.join(P._instance(c, self.vars[c.name], 'binary32', 24, 128, k)[:-1])
              for k in (2049, 2050)}
        self.assertIn(at[2049], self.audit)
        self.assertIn('\n' + at[2049] + '\n', text)
        self.assertIn('\nFail ' + at[2050] + '\n', text)

    def test_proved_and_max_k(self):
        """proved and max_k: the boundary of each format, the kernels by name or entry, and the
        claims' formats."""
        P = upward_generic_proofs
        self.assertEqual(P.max_k('mul', 24), 2049)
        self.assertEqual(P.max_k('upward_sqr_k', 53), 47453133)
        self.assertIsNone(P.max_k('add', 53))
        for kernel in ('mul', 'sqr', 'mul_num'):
            for prec in (6, 24, 53):
                m = P.max_k(kernel, prec)
                self.assertTrue(P.proved(kernel, m, prec))
                self.assertFalse(P.proved(kernel, m + 1, prec))
                self.assertLessEqual(4 * (m - 1) ** 2, 2 ** prec)
                self.assertGreater(4 * m ** 2, 2 ** prec)
            self.assertFalse(P.proved(kernel, 2, 53))
            self.assertTrue(P.proved(kernel, 4, 6))
            self.assertFalse(P.proved(kernel, 4, 5))
        for kernel in ('add', 'sub', 'neg', 'add_num'):
            self.assertTrue(P.proved(kernel, 2, 1))
            self.assertTrue(P.proved(kernel, 10 ** 9, 24))
            self.assertFalse(P.proved(kernel, 1, 53))
        self.assertFalse(P.proved('mul_special', 4, 53))
        self.assertFalse(P.proved('mul_special_k', 4, 53))
        for k in self.claims['kernels']:
            c = P.claim(k['name'])
            self.assertEqual(P.ENTRIES[k['entry']], k['name'])
            self.assertEqual(k['ieee_theorem']['file'] + ' ' + k['ieee_theorem']['name'], c.theorem)
            self.assertEqual(k['min_k'], c.min_k)
            for fmt, p, _ in P.FORMATS:
                self.assertEqual(k['formats'][fmt]['max_k'], P.max_k(c.name, p))
                self.assertEqual(k['formats'][fmt]['prec'], p)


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
