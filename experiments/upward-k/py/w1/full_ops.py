# The operation count of the variant `full` of bottom_exact.py, in the reference model's counted
# operations (../upk.py, Ops), against the current network add_k (m = k - 1) with its guard.
#   full: add_k's levels with the bottom level gathered exactly too, then the 3k - 2 exact terms
#   renormalized by full passes (renorm with as many limbs as terms: every error kept) until the
#   list is canonical, then its first k limbs. A straight-line listing cannot loop, so it would
#   run a fixed number N of full passes (the largest measured), and the test only to choose.
# Prints, per k: the operations of add_k alone and with its guard's tests (one lane), of the full
# variant's network part, of one full pass, and of the straight-line variant with N passes; and
# the ratio to add_k with its tests.
import os, sys
from fractions import Fraction as Q
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import upk

def exact_terms(o, x, y):
    k = len(x)
    s0, cs = upk.heads(o, x[0], y[0], k - 1)
    S, E = [None] * k, [None] * k
    for i in range(1, k):
        S[i], E[i] = upk.two_sum_nonpos(o, x[i], y[i])
    carries = []
    t = [None] * (k + 1)
    for j in range(1, k):
        L = [cs[j - 1], S[j]] + ([E[j - 1]] if j >= 2 else []) + carries
        acc = L[0]; carries = []
        for term in L[1:]:
            acc, err = upk.two_sum_nonpos(o, acc, term)
            carries.append(err)
        t[j] = acc
    L = [E[k - 1]] + carries
    acc = L[0]; errs = []
    for term in L[1:]:
        acc, err = upk.two_sum_nonpos(o, acc, term)
        errs.append(err)
    v, g = upk.two_sum(o, s0, t[1])
    return [v, g] + t[2:k] + [acc] + errs

def count(fn):
    fm = upk.Fmt(53, -1074)
    o = upk.Ops(fm)
    fn(o)
    return o.total()

def operands(k):
    # any operands: the networks are straight-line, the counts do not depend on the values
    x = [Q(3, 2)] + [Q(-1, 2 ** (60 * i)) for i in range(1, k)]
    y = [Q(-5, 4)] + [Q(-1, 2 ** (60 * i + 7)) for i in range(1, k)]
    return x, y

N_MEASURED = {3: 3, 4: 5, 5: 6}   # bottom_exact.py: the most full passes any case needed (p = 4)

for k in (3, 4, 5):
    x, y = operands(k)
    n_terms = len(exact_terms(upk.Ops(upk.Fmt(53, -1074)), x, y))
    net = count(lambda o: upk.add_k(o, x, y))
    tests = (k - 2) * 1                       # the test: k - 2 comparisons of pairs (the last is free)
    guard_pass = count(lambda o: upk.renorm(o, [Q(0)] * k, k)) + tests
    terms = count(lambda o: exact_terms(o, x, y))
    full_pass = count(lambda o: upk.renorm(o, [Q(0)] * n_terms, n_terms))
    N = N_MEASURED[k]
    straight = terms + N * full_pass + N * (n_terms - 1)   # each pass's test: n - 1 pair comparisons
    print('k=%d: add_k %d operations, + its test %d, each guard pass %d (at most %d passes: %d in all); '
          'full: terms %d (%d of them), one full pass %d, straight-line with N = %d passes and tests %d '
          '(%.1f times add_k with its test)'
          % (k, net, net + tests, guard_pass, k - 2, net + tests + (k - 2) * guard_pass, terms,
             n_terms, full_pass, N, straight, straight / (net + tests)))
