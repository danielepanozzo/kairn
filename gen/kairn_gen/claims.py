"""gen/claims.json: what every kernel claims (architecture.md, "Claims").

The only thing the oracle and the documentation learn from the generator. The constants of each
error claim are also given per named format as exact fractions, computed here with the parser of
expr.py, so that the oracle never evaluates a `c` itself.
"""
import json
from fractions import Fraction

from . import expr, interp, ir

SCHEMA = 1
INSTANCE_FORMATS = ('binary64', 'binary32')


def _requires(r):
    return f'{r[0]}({", ".join(r[1:])})'


def instance(entry, fmt):
    """rel = c u^k and abs = t eta of one error entry, in format fmt, as exact fractions, and for
    an entry with a denominator (tden=, den=: a quotient or a square root) abs_den = tden eta, the
    numerator of the term abs_den / |den| of its bound."""
    u = Fraction(1, 2 ** fmt.p)
    eta = Fraction(2) ** fmt.qmin
    rel = expr.evaluate(expr.parse(entry['c']), {'u': u}) * u ** entry['k']
    out = {'rel': str(rel), 'abs': str(expr.evaluate(expr.parse(entry['t']), {}) * eta)}
    if entry.get('tden') is not None:
        out['abs_den'] = str(expr.evaluate(expr.parse(entry['tden']), {}) * eta)
    return out


def _group(g):
    # A limb group has no type, the default; a mask says so.
    out = {'name': g.name, 'limbs': len(g.limbs)}
    if g.kind == ir.MASK:
        out['type'] = 'mask'
    return out


def _theorem(t):
    return {'file': t[0], 'name': t[1]} if t else None


def kernel_claims(k, kernels):
    """One kernel's entry. A kernel of the extended domain (architecture.md, "Claims of the
    non-finite layer") says so with `domain`, and gives `ieee_status`, and `ieee_theorem` once
    that is proved; one of the finite domain has neither field, as before. A kernel without a
    real-model statement (ir.Kernel.real_model: the full kernels, the full Ball kernels, the
    constructors) says so with `"ieee_only": true` after `domain`; every other kernel has no such
    field. A kernel that makes a ball from its inputs has no `value`. A kernel of the upward family
    (the round-up interval, docs/developer/design/upward.md, "Claims and the oracle") says
    `"rounding": "upward"` after `ieee_only`, a field written only in its entries: every operation
    of the kernel rounds upward and its runner holds the mode; its pairs are one-limb inputs and
    outputs named by their lanes."""
    errors = [e for e in k.ensures if e['kind'] == 'error']
    # Always a list, one object per error entry in the order of `ensures` (second wave).
    instances = {name: [instance(e, interp.parse_format(name)) for e in errors]
                 for name in INSTANCE_FORMATS}
    out = {'name': k.name}
    if k.extended:
        out['domain'] = 'extended'
    if not k.real_model:
        out['ieee_only'] = True
    if k.upward or k.upward2:
        out['rounding'] = k.rounding
    out.update(inputs=[_group(g) for g in k.inputs], outputs=[_group(g) for g in k.outputs])
    if k.value is not None:
        out['value'] = k.value
    out.update(requires=[_requires(r) for r in k.requires], ensures=[dict(e) for e in k.ensures],
               min_precision=k.min_precision, status=k.status)
    if k.extended:
        out['ieee_status'] = k.ieee_status
    out['theorem'] = _theorem(k.theorem)
    if k.ieee_theorem:
        out['ieee_theorem'] = _theorem(k.ieee_theorem)
    out.update(source={'cite': k.source, 'license': k.license}, flops=ir.flops(k, kernels),
               instances=instances)
    return out


# The lanes of the registers of the packed forms (simd.py): the number W of the lane order that
# F_packed computes, per format and backend. The claims hold for every W; these are the ones the
# library's packed code uses, which a judge should see most.
PACKED_LANES = {'binary64': {'avx2': 4, 'neon': 2}, 'binary32': {'avx2': 8, 'neon': 4}}


def fold_instance(entry, fmt, kernels):
    """eps, term and tau of a fold_error entry, in format fmt, as exact fractions."""
    from . import consts
    return {key: str(consts.evaluate(expr.parse(entry[key]), kernels, fmt.p, fmt.qmin)) for key in ('eps', 'term', 'tau')}


def map_claims(fd, kernels):
    """One map's entry (architecture.md, "Claims of Milestone 2", maps): the arrays read, the
    scalars, the array written, the mask; the value of one written element; the requirements of
    each element and of the scalars; entries (each written element satisfies the claims of the
    step, `step`, of the scalars and its element, given to the step's inputs in the order of
    `step_args`) and finite_or_nan; the check, the orders, the statuses."""
    out = {'name': fd.name, 'map': True}
    if fd.extended:
        out['domain'] = 'extended'
    out['arrays'] = [{'name': g.name, 'limbs': len(g.limbs), 'role': fd.roles[g.name]} for g in fd.arrays]
    out['scalars'] = [{'name': g.name, 'limbs': len(g.limbs), 'role': fd.roles[g.name]} for g in fd.scalars]
    out['writes'] = [_group(g) for g in fd.writes]
    out['outputs'] = [_group(fd.state)]
    out['value'] = fd.value
    out['requires'] = [_requires(r) for r in fd.requires]
    out['ensures'] = [dict(e, kernel=fd.step[0]) if e['kind'] == 'entries' else dict(e) for e in fd.ensures]
    out['orders'] = list(fd.orders)
    out['packed_lanes'] = PACKED_LANES
    out['step'] = fd.step[0]
    out['step_args'] = list(fd.step[1])
    out['check'] = fd.check
    out['min_precision'] = fd.min_precision
    out['status'] = fd.status
    out['theorem'] = {'file': fd.theorem, 'name': f'{fd.name}_correct'} if fd.theorem else None
    out['source'] = {'cite': fd.source, 'license': fd.license}
    return out


def conv_claims(fd, kernels):
    """One convolution's entry (architecture.md, "Claims of Milestone 2", convolutions): the two
    arrays, each of its own length, the array written, the mask; the value of a term; the
    requirements of each entry of either array; coefficients (each coefficient satisfies the claims
    of the fold `coefficients` on its own terms) and finite_or_nan; the check, the order, the
    statuses."""
    out = {'name': fd.name, 'conv': True}
    if fd.extended:
        out['domain'] = 'extended'
    out['arrays'] = [{'name': g.name, 'limbs': len(g.limbs), 'role': fd.roles[g.name]} for g in fd.arrays]
    out['writes'] = [_group(g) for g in fd.writes]
    out['outputs'] = [_group(fd.state)]
    out['value'] = fd.value
    out['requires'] = [_requires(r) for r in fd.requires]
    out['ensures'] = [dict(e, fold=fd.coefficients) if e['kind'] == 'coefficients' else dict(e) for e in fd.ensures]
    out['orders'] = list(fd.orders)
    out['coefficients'] = fd.coefficients
    out['check'] = fd.check
    out['min_precision'] = fd.min_precision
    out['status'] = fd.status
    out['theorem'] = {'file': fd.theorem, 'name': f'{fd.name}_correct'} if fd.theorem else None
    out['source'] = {'cite': fd.source, 'license': fd.license}
    return out


def bv_claims(fd, kernels):
    """One ball vector's entry (architecture.md, "Claims of Milestone 2", ball vectors): the arrays of
    centers read, the scalars (the radii and the others), the centers written, the radius and the flag;
    the value of one center written; ball_vector of each operand; encloses_entries; the parts, the
    orders, the statuses."""
    out = {'name': fd.name, 'bv': True}
    if fd.extended:
        out['domain'] = 'extended'
    out['arrays'] = [{'name': g.name, 'limbs': len(g.limbs), 'role': fd.roles[g.name]} for g in fd.arrays]
    out['scalars'] = [{'name': g.name, 'limbs': len(g.limbs), 'role': fd.roles[g.name]} for g in fd.scalars]
    out['writes'] = [_group(g) for g in fd.writes]
    out['outputs'] = [_group(g) for g in fd.outputs]
    out['value'] = fd.value
    out['requires'] = [_requires(r) for r in fd.requires]
    out['ensures'] = [dict(e) for e in fd.ensures]
    out['orders'] = list(fd.orders)
    out['packed_lanes'] = PACKED_LANES
    out['step'] = fd.step[0]
    out['step_args'] = list(fd.step[1])
    out['record'] = fd.record[0]
    if fd.exact_mask is not None:
        # Exact under conditions (bv_mul_pow2_k): the step's second output, the mask that its entry is
        # exact, and-ed over the entries into the state's mask, which the radius takes (radius_args).
        out['exactness'] = {'mask': fd.exact_mask[1], 'state': fd.exact_mask[0]}
    out['combine'] = fd.combine[0]
    out['radius'] = fd.radius[0]
    out['radius_args'] = list(fd.radius[1])
    out['finish'] = fd.finish[0]
    out['min_precision'] = fd.min_precision
    out['status'] = fd.status
    out['theorem'] = {'file': fd.theorem, 'name': f'{fd.name}_correct'} if fd.theorem else None
    out['source'] = {'cite': fd.source, 'license': fd.license}
    return out


def bv_conv_claims(fd, kernels):
    """One product of two BallVectors' entry (architecture.md, "Claims of Milestone 2", the product of two
    BallVectors): the two arrays of centers, each of its own length, the radii, the coefficients written,
    the radius and the flag; the value of a term; ball_vector of each operand; encloses_coefficients; the
    parts (the convolution of the centers, the records of the maxima, the count, the bound, the radius,
    the finish); the order; the statuses."""
    out = {'name': fd.name, 'bv_conv': True}
    if fd.extended:
        out['domain'] = 'extended'
    out['arrays'] = [{'name': g.name, 'limbs': len(g.limbs), 'role': fd.roles[g.name]} for g in fd.arrays]
    out['scalars'] = [{'name': g.name, 'limbs': len(g.limbs), 'role': fd.roles[g.name]} for g in fd.scalars]
    out['writes'] = [_group(g) for g in fd.writes]
    out['outputs'] = [_group(g) for g in fd.outputs]
    out['value'] = fd.value
    out['requires'] = [_requires(r) for r in fd.requires]
    out['ensures'] = [dict(e) for e in fd.ensures]
    out['orders'] = list(fd.orders)
    out['centers'] = fd.centers
    out['records'] = [r[0] for r in fd.records]
    out['count'] = 'min(n_x,n_y)'
    out['bound'] = fd.bound[0]
    out['radius'] = fd.radius[0]
    out['radius_args'] = list(fd.radius[1])
    out['finish'] = fd.finish[0]
    out['min_precision'] = fd.min_precision
    out['status'] = fd.status
    out['theorem'] = {'file': fd.theorem, 'name': f'{fd.name}_correct'} if fd.theorem else None
    out['source'] = {'cite': fd.source, 'license': fd.license}
    return out


def fold_claims(fd, kernels):
    """One fold's entry (architecture.md, "Claims of Milestone 2", folds): the arrays and their
    roles, the results, the value of an element, the requirements of each element, the claims
    with the heights of the bound per order, the parts, the orders and the lanes of the packed
    forms, the statuses."""
    errors = [e for e in fd.ensures if e['kind'] == 'fold_error']
    out = {'name': fd.name}
    if fd.extended:
        out['domain'] = 'extended'
    out['arrays'] = [{'name': g.name, 'limbs': len(g.limbs), 'role': fd.roles[g.name]} for g in fd.arrays]
    out['outputs'] = [_group(g) for g in fd.results()]
    out['value'] = fd.value
    out['requires'] = [_requires(r) for r in fd.requires]
    ensures = []
    for e in fd.ensures:
        if e['kind'] == 'fold_error':
            ensures.append({'kind': 'fold_error', 'of': e['of'], 'eps': e['eps'], 'term': e['term'], 'tau': e['tau'],
                            'heights': {order: {'rel': e['rel'], 'abs': e['abs']} for order in fd.orders}})
        else:
            ensures.append(dict(e))
    out['ensures'] = ensures
    out['orders'] = list(fd.orders)
    out['packed_lanes'] = PACKED_LANES
    out['step'] = fd.step[0]
    out['combine'] = fd.combine[0] if fd.combine else None
    out['finish'] = fd.finish[0] if fd.finish else None
    out['min_precision'] = fd.min_precision
    out['status'] = fd.status
    out['theorems'] = {order: ({'file': fd.theorem, 'name': fd.theorem_name(order)} if fd.theorem else None)
                       for order in fd.orders}
    out['source'] = {'cite': fd.source, 'license': fd.license}
    out['instances'] = {name: [fold_instance(e, interp.parse_format(name), kernels) for e in errors]
                        for name in INSTANCE_FORMATS}
    return out


def claims(kernels):
    """The document: every kernel in output order, then those of the upward family (ir.KernelSet.upward),
    in theirs, so that the entries of the other kernels are what they were before the family existed;
    then the folds."""
    upward = getattr(kernels, 'upward', {})
    doc = {'schema': SCHEMA, 'kernels': [kernel_claims(k, kernels) for k in kernels.values()] +
           [kernel_claims(k, upward) for k in upward.values()]}
    folds = getattr(kernels, 'folds', {})
    if folds:
        doc['folds'] = [(map_claims if fd.is_map else conv_claims if fd.is_conv else bv_claims if fd.is_bv else
                         bv_conv_claims if fd.is_bv_conv else fold_claims)(fd, kernels) for fd in folds.values()]
    return json.dumps(doc, indent=2) + '\n'


def claims_upward2(kernels):
    """gen/claims_upward2.json: the kernels of the two-limb round-up interval (ir.KernelSet.upward2,
    docs/developer/design/upward-multi.md), in their order, in the document of gen/claims.json (its
    schema, its fields), a file of its own so that gen/claims.json stays what it was. Each says its
    rounding (upward; nearest for the conversion to the default type), and names its states
    bound-major: {"upper": [UH, UL], "nlower": [NH, NL]}, required upward(UH, UL, NH, NL)."""
    upward2 = getattr(kernels, 'upward2', {})
    doc = {'schema': SCHEMA, 'kernels': [kernel_claims(k, upward2) for k in upward2.values()]}
    return json.dumps(doc, indent=2) + '\n'


def claims_upward4(kernels):
    """gen/claims_upward4.json: the kernels of the four-limb round-up interval (ir.KernelSet.upward4,
    docs/developer/design/upward-k.md), stage 1, UNVERIFIED except those proved
    (upward_k.IEEE_THEOREMS), in the document of gen/claims.json, as gen/claims_upward2.json has the
    two-limb ones. A state of four limbs is named bound-major, {"upper": [U0, U1, U2, U3], "nlower": [N0, N1, N2, N3]},
    required upward(U0, U1, U2, U3, N0, N1, N2, N3)."""
    upward4 = getattr(kernels, 'upward4', {})
    doc = {'schema': SCHEMA, 'kernels': [kernel_claims(k, upward4) for k in upward4.values()]}
    return json.dumps(doc, indent=2) + '\n'
