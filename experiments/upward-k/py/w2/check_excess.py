# Step W2: the intermediate claims of the proof of the sum's MIXED width bound
# (proofs/theories/UpwardKRealSumExcess.v), checked on the exact model before the proof.
#
# UpwardKRealSumExcess.gadd_excess proves, for canonical x, y of k >= 3 limbs, m >= k - 1,
# 4 <= p and 2k + 1 <= 2^p, with u = 2^-p, rho = 2u, v = sum x + sum y:
#   0 <= E = sum(gadd) - v <= 2^(k+2) u^k |v| + D_k u^(k+1) (|sum x| + |sum y|),
#   D_k = 2^(k+2) (3 lev_c(0, k-1, 1) + 8)   (D_3 = 4480, D_4 = 66176),
# with no term for underflow. The proof writes E = H + d_b + d_rn (the head cascade's last term,
# the bottom level's rounding, the renormalization's last sum) and bounds each piece; this script
# checks every intermediate claim the proof states, in exact integer arithmetic (../w1/sim.py,
# counts of eta), on canonical operands: deep cancellations (x of value X, y the canonical
# expansion of -X + D), random canonical pairs, opposite heads with full tails; small differences
# reach the subnormal range. It prints, per (p, k), the count of failures of each claim (none
# expected when 4 <= p and 2k + 1 <= 2^p) and the largest ratios met; exit status 1 if any failed.
#   python3 check_excess.py seed p trials kmax
import os, sys, random
from fractions import Fraction as Fr
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'w1'))
from sim import F, two_sum, two_sum_nonpos, rusum_left, peel, canonical, rand_canonical, add_k


def ulp(f, x):
    return 1 if x == 0 else 1 << f.q(x)


def vsum(f, L):
    v = L[-1]
    es = []
    for a in reversed(L[:-1]):
        v, w = two_sum_nonpos(f, a, v)
        es.append(w)
    es.reverse()
    return v, es


def lev_c(L, n, G):
    # the proof's constant of the bottom level (UpwardKRealSumExcess.lev_c)
    while n > 0:
        L, n, G = L + 2, n - 1, 2 + (1 + L) * G
    return L * G


def gen(f, k, p, trial):
    kind = trial % 6
    SC = 40 + p * (k + 3)
    if kind == 4:
        te = random.randint(1, SC)
        x = rand_canonical(f, k, te)
        y = rand_canonical(f, k, random.choice([te, te - random.randint(0, 3 * p),
                                                 random.randint(1, SC)]))
        return x, y
    if kind == 5:
        # opposite heads, full tails (the largest tails the canonical ranges allow)
        te = random.randint(p + 2, SC)
        x = rand_canonical(f, k, te)
        y = [-x[0] + random.choice([1, -1]) * random.randint(0, 4) * ulp(f, x[0])]
        y[0] = f.ru(y[0])
        for i in range(1, k):
            g = y[-1] - f.pred(y[-1]) if y[-1] != 0 else 0
            y.append(f.ru(-(g - 1)) if g > 1 else 0)
        return x, y
    if kind == 3 and random.random() < 0.5:
        SC = random.randint(p, 3 * p)
    X = random.randint(1 << (SC - 1), 1 << SC) * random.choice([1, -1])
    if kind == 0:
        Y = random.randint(1 << max(0, SC - 1 - random.randint(0, 3 * p)), 1 << SC) * \
            random.choice([1, -1])
    else:
        j = random.randint(0, k + 1)
        sh = SC - p * j - random.randint(-2, p + 2)
        D = random.randint(-(1 << sh), 1 << sh) if sh > 0 else random.randint(-3, 3)
        Y = -X + D
    return peel(f, X, k), peel(f, Y, k)


def main():
    seed, p, N, kmax = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    random.seed(seed)
    f = F(p)
    u = Fr(1, 1 << p)
    rho = 2 * u
    failed = False
    for k in range(3, kmax + 1):
        bad = {}
        worst = {}
        cases = 0

        def W(key, val):
            if val > worst.get(key, -1):
                worst[key] = val

        def B(key):
            bad[key] = bad.get(key, 0) + 1

        beta = lev_c(0, k - 1, 1)
        Dk = 2 ** (k + 2) * (3 * beta + 8)
        for trial in range(N):
            x, y = gen(f, k, p, trial)
            if not (canonical(f, x) and canonical(f, y)):
                continue
            cases += 1
            x0, y0 = x[0], y[0]
            X = abs(x0) + abs(y0)
            Wt = abs(sum(x)) + abs(sum(y))
            vex = sum(x) + sum(y)
            V = abs(vex)
            # heads_exact: the cascade's differences are exact, eps_(i+1) <= rho eps_i
            s0, c1 = two_sum(f, x0, y0)
            sig = abs(s0)
            a, b = (x0, y0) if abs(x0) >= abs(y0) else (y0, x0)
            n = f.ru(a - s0)
            if n != a - s0: B('n_0 exact')
            cs = [c1]
            prev = c1
            for _ in range(2, k):
                nn = f.ru(n - prev)
                if nn != n - prev: B('n_i exact')
                n = nn
                prev = f.ru(b + n)
                cs.append(prev)
            if c1 != f.ru(b + (a - s0)): B('c_1 = RU(b + n_0)')
            nn = a - s0
            eps = [s0 - (a + b)]
            for c in cs:
                e_ = c - (b + nn)
                if e_ < 0: B('eps_i >= 0')
                if e_ > rho * eps[-1]: B('eps_(i+1) <= rho eps_i')
                if abs(c) > eps[-1]: B('|c_(i+1)| <= eps_i')
                eps.append(e_)
                nn = nn - c
            if eps[0] > rho * sig: B('eps0 <= rho |s0|')
            H = s0 + sum(cs) - (x0 + y0)
            if H != eps[-1]: B('H = eps_(k-1)')
            if H > rho ** (k - 1) * eps[0]: B('H <= rho^(k-1) eps0')
            if b <= 0 and c1 != -eps[0]: B('b <= 0: c_1 = -eps0')
            if b <= 0 and any(c != 0 for c in cs[1:]): B('b <= 0: c_i = 0, i >= 2')
            if -sum(cs[1:]) > rho * eps[0]: B('-(c_2 + ...) <= rho eps0')
            Z1 = eps[0] + rho * X
            # canon_geo, canon_head_tail: the operands
            for z in (x, y):
                for j in range(1, k):
                    if abs(z[j]) > rho * abs(z[j - 1]): B('|z_j| <= rho |z_(j-1)|')
                    if abs(sum(z[j:])) > rho * abs(z[j - 1]): B('|z_j + ...| <= rho |z_(j-1)|')
            if (1 - rho) * X > Wt: B('(1 - rho) X <= W')
            # zipw_geo, lvl_ok: the pairs and the inputs of the levels
            S, E = [None] * k, [None] * k
            for i in range(1, k):
                S[i], E[i] = two_sum_nonpos(f, x[i], y[i])
                if abs(E[i]) > rho * abs(S[i]): B('|E_i| <= rho |S_i|')
                if abs(cs[i - 1]) + abs(S[i]) > rho ** (i - 1) * Z1: B('lvl_ok c + S')
                if abs(E[i]) > rho ** i * Z1: B('lvl_ok E')
            # gather_main: the levels, exact but the bottom
            carries = []
            t = [None] * (k + 1)
            for j in range(1, k):
                L = [cs[j - 1], S[j]] + ([E[j - 1]] if j >= 2 else []) + carries
                acc = L[0]
                carries = []
                for term in L[1:]:
                    acc, err = two_sum_nonpos(f, acc, term)
                    if abs(err) > rho * abs(acc): B('|err| <= rho |acc|')
                    carries.append(err)
                t[j] = acc
                if acc + sum(carries) != sum(L): B('level exact')
            Lk = [E[k - 1]] + carries
            t[k] = rusum_left(f, Lk)
            dbot = t[k] - sum(Lk)
            if dbot < 0: B('d_b >= 0')
            if dbot > (len(Lk) - 1) * rho * abs(t[k]): B('d_b <= n rho |t_k|')
            if dbot > beta * rho ** k * Z1: B('d_b <= lev_c rho^k Z1')
            if abs(t[1]) > eps[0] + rho * X: B('|t_1| <= eps0 + rho X')
            T = abs(sum(t[2:]))
            if T > 2 * rho * eps[0] + 3 * rho ** 2 * X: B('T <= 2 rho eps0 + 3 rho^2 X')
            # the top two_sum, exact; the renormalization, exact but its last sum
            v1, g = two_sum(f, s0, t[1])
            if v1 + g != s0 + t[1]: B('top two_sum exact')
            if abs(g) > rho * abs(v1): B('|g| <= rho |v|')
            c = [g] + t[2:k + 1]
            V1, _ = vsum(f, c)
            z0, w1 = two_sum(f, v1, V1)
            if z0 + w1 != v1 + V1: B('renorm top exact')
            Tl = c
            while len(Tl) > 2:
                Lp = sum(Tl)
                _, Tl = vsum(f, Tl)
                if abs(sum(Tl)) > rho * abs(Lp): B('vsum errors <= rho |input|')
            drn = f.ru(Tl[0] + Tl[1]) - (Tl[0] + Tl[1])
            if drn > rho ** (k - 1) * abs(sum(c)): B('d_rn <= rho^(k-1) |c|')
            Ex = H + dbot + drn
            if sum(add_k(f, x, y, k - 1)) - vex != Ex: B('E = H + d_b + d_rn (the network)')
            if Ex > 3 * rho ** k * V + (3 * beta + 8) * rho ** (k + 1) * X: B('add_k_excess_rho')
            bound = 2 ** (k + 2) * u ** k * V + Dk * u ** (k + 1) * Wt
            if Ex > bound: B('gadd_excess')
            if Ex > Dk * (u ** k * V + u ** (k + 1) * Wt): B('gadd_excess_mixed')
            if V + Wt:
                W('E / (u^k |v| + u^(k+1) W)', Fr(Ex) / (u ** k * V + u ** (k + 1) * Wt))
                W('E / proved bound', Fr(Ex) / bound)
            if X:
                W('d_b / (rho^(k+1) X)', Fr(dbot) / (rho ** (k + 1) * X))
        print('p %d k %d cases %d failures %s' % (p, k, cases, bad))
        for key in sorted(worst):
            print('   %-28s %.4f' % (key, float(worst[key])))
        sys.stdout.flush()
        failed = failed or bool(bad)
    return 1 if failed else 0


sys.exit(main())
