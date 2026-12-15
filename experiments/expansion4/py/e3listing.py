"""EXPERIMENT (step E3), evidence, not proof: the network of rocq/E4Add.v, now proofs/theories/Add44Value.v (add44_gates, registers) and the
listing of gen/kernels/add_4_4.kernel compute the same results, on random binary64 operands (Python's
floats round to nearest, ties to even).
   python3 experiments/expansion4/py/e3listing.py gen/kernels/add_4_4.kernel   (from the repository root)"""
import random, re, sys, math
kern = open(sys.argv[1]).read().split('\n')
ops = [l for l in kern if '=' in l and ('two_sum' in l or 'add(' in l) and not l.startswith('#') and ':' not in l.split('=')[0]]
def ts(a, b):
    s = a + b; bb = s - a; return s, (a - (s - bb)) + (b - bb)
def fts(a, b):
    s = a + b; return s, b - (s - a)
def run_kernel(x, y):
    env = {'x0': x[0], 'x1': x[1], 'x2': x[2], 'x3': x[3], 'y0': y[0], 'y1': y[1], 'y2': y[2], 'y3': y[3]}
    for l in ops:
        lhs, rhs = [t.strip() for t in l.split('=', 1)]
        f, args = re.match(r'(\w+)\((.*)\)', rhs).groups()
        a, b = [env[t.strip()] for t in args.split(',')]
        if f == 'add':
            env[lhs] = a + b
        else:
            u, v = [t.strip() for t in lhs.strip('()').split(',')]
            env[u], env[v] = (ts if f == 'two_sum' else fts)(a, b)
    return (env['z0'], env['z1'], env['z2'], env['z3'])
G = "TS 0 1; TS 2 3; TS 4 5; TS 6 7; FS 0 2; PL 1 7; TS 3 4; TS 5 6; TS 1 6; FS 2 3; TS 4 5; FS 0 2; FS 3 4; TS 1 3; FS 2 6; PL 4 5; TS 1 2; TS 3 4; FS 0 1; TS 2 3; PL 4 6; FS 1 2; TS 3 4; FS 0 1; FS 2 3; FS 1 2; PL 3 4; FS 0 1; FS 2 3; FS 1 2; FS 2 3"
gates = [(g.split()[0], int(g.split()[1]), int(g.split()[2])) for g in G.split(';')]
def run_rocq(x, y):
    r = [x[0], y[0], x[1], y[1], x[2], y[2], x[3], y[3]]
    for k, i, j in gates:
        if k == 'PL':
            r[i], r[j] = r[i] + r[j], 0.0
        else:
            r[i], r[j] = (ts if k == 'TS' else fts)(r[i], r[j])
    return tuple(r[:4])
def norm4():
    v = [random.uniform(-1, 1) * 2.0 ** random.randint(-60, 60)]
    for i in range(3):
        u = math.ulp(v[-1]) if v[-1] != 0 else 0.0
        w = random.choice([random.uniform(-0.5, 0.5) * u, 0.5 * u * random.choice([-1, 1]), random.uniform(-0.5, 0.5) * u * 2.0 ** -random.randint(0, 40)])
        v.append(w)
        if v[-2] + v[-1] != v[-2]:
            v[-1] = 0.0
    return v
random.seed(1)
n = diff = 0
for it in range(200000):
    if it % 2:
        x, y = norm4(), norm4()
        if random.random() < 0.3:
            y = [-t for t in x[:1]] + norm4()[1:]
    else:
        x = [random.uniform(-1, 1) * 2.0 ** random.randint(-30, 30) for _ in range(4)]
        y = [random.uniform(-1, 1) * 2.0 ** random.randint(-30, 30) for _ in range(4)]
    a, b = run_kernel(x, y), run_rocq(x, y)
    n += 1
    if a != b:
        diff += 1
        if diff < 5: print('DIFF', x, y, a, b)
print(len(ops), 'operations of the listing;', n, 'cases;', diff, 'differences')
