// Step E2: CDCL(T) for integer difference logic (x - y <= c), for the abstraction of py/e2abs.py.
// Reads a problem (py/e2emit.py), prints UNSAT and the core (original clause ids), or SAT, a model and
// the number of unsatisfied clauses (0: a valid model of the abstraction). EXPERIMENT, not shipped.
//   c++ -std=c++17 -O2 -o e2dl e2dl.cpp; e2dl problem.txt [conflict budget]
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
#include <unordered_map>

using namespace std;
typedef long long ll;

struct Atom { int x, y; ll c; };   // x - y <= c
static vector<Atom> atoms;         // index from 1
static int nv;
// literal: 2*a for atom a true, 2*a+1 for false
static inline int var(int l) { return l >> 1; }
static inline int negl(int l) { return l ^ 1; }
static inline void edge_of(int l, int& from, int& to, ll& w) {
    const Atom& a = atoms[var(l)];
    if (!(l & 1)) { from = a.y; to = a.x; w = a.c; }        // x - y <= c : y -> x weight c
    else { from = a.x; to = a.y; w = -a.c - 1; }             // y - x <= -c-1 : x -> y
}

struct Clause { vector<int> lits; vector<int> ante; int orig; bool theory; };
static vector<Clause> C;
static vector<signed char> val;    // per atom: -1 unassigned, 0 false, 1 true
static vector<int> lev, rsn;       // reason clause id or -1
static vector<int> trail, lim;
static vector<vector<int>> watches; // per literal: clause ids watching it
static vector<double> act; static double inc_ = 1;
static vector<signed char> phase;
// theory
struct E { int to; ll w; int lit; };
static vector<vector<E>> out;
static vector<ll> pi;
struct PT { int kind; int a; ll b; };   // kind 0: edge pushed at out[a]; 1: pi[a] was b
static vector<PT> ptrail;
static vector<int> plim;
static long long nconf = 0;

static inline int litval(int l) { int v = val[var(l)]; if (v < 0) return -1; return (l & 1) ? !v : v; }

static vector<int> par_lit; static vector<int> par_node; static vector<int> stamp; static int stampc = 0;
static bool theory_add(int l, vector<int>& cyc) {
    int from, to; ll w; edge_of(l, from, to, w);
    out[from].push_back({to, w, l});
    ptrail.push_back({0, from, 0});
    if (pi[to] <= pi[from] + w) return true;
    ++stampc;
    stamp[to] = stampc; par_node[to] = from; par_lit[to] = l;
    ptrail.push_back({1, to, pi[to]});
    pi[to] = pi[from] + w;
    vector<int> st{to};
    while (!st.empty()) {
        int u = st.back(); st.pop_back();
        ll pu = pi[u];
        for (const E& e : out[u]) {
            if (pi[e.to] > pu + e.w) {
                if (e.to == from) {
                    cyc.clear(); cyc.push_back(e.lit);
                    int cur = u;
                    while (cur != to) { cyc.push_back(par_lit[cur]); cur = par_node[cur]; }
                    cyc.push_back(l);
                    return false;
                }
                ptrail.push_back({1, e.to, pi[e.to]});
                pi[e.to] = pu + e.w;
                stamp[e.to] = stampc; par_node[e.to] = u; par_lit[e.to] = e.lit;
                st.push_back(e.to);
            }
        }
    }
    return true;
}

static int add_clause(vector<int> lits, vector<int> ante, int orig, bool th) {
    sort(lits.begin(), lits.end()); lits.erase(unique(lits.begin(), lits.end()), lits.end());
    C.push_back({lits, ante, orig, th});
    int id = (int)C.size() - 1;
    if (lits.size() >= 1) watches[lits[0]].push_back(id);
    if (lits.size() >= 2) watches[lits[1]].push_back(id);
    return id;
}

static int qhead = 0;
static int assign(int l, int r) {   // returns conflict clause id (theory) or -1
    int a = var(l);
    val[a] = (l & 1) ? 0 : 1; lev[a] = (int)lim.size(); rsn[a] = r; phase[a] = val[a];
    trail.push_back(l);
    vector<int> cyc;
    if (!theory_add(l, cyc)) {
        vector<int> cl; for (int x : cyc) cl.push_back(negl(x));
        int id = add_clause(cl, {}, -1, true);
        return id;
    }
    return -1;
}

// make the watched pair valid for clause id; returns: 0 ok, 1 unit-assigned, 2 conflict
static int propagate() {   // returns conflict clause id or -1
    while (qhead < (int)trail.size()) {
        int l = trail[qhead++];
        int fl = negl(l);   // literal now false
        vector<int>& ws = watches[fl];
        for (size_t i = 0; i < ws.size();) {
            int ci = ws[i];
            Clause& c = C[ci];
            vector<int>& L = c.lits;
            if (L.size() == 1) { if (L[0] == fl) return ci; ws[i] = ws.back(); ws.pop_back(); continue; }
            if (L[0] != fl && L[1] != fl) { ws[i] = ws.back(); ws.pop_back(); continue; }
            if (L[0] == fl) swap(L[0], L[1]);
            if (litval(L[0]) == 1) { ++i; continue; }
            bool found = false;
            for (size_t k = 2; k < L.size(); ++k)
                if (litval(L[k]) != 0) {
                    swap(L[1], L[k]);
                    watches[L[1]].push_back(ci);
                    ws[i] = ws.back(); ws.pop_back();
                    found = true; break;
                }
            if (found) continue;
            if (litval(L[0]) == 0) return ci;
            int t = assign(L[0], ci);
            if (t >= 0) return t;
            ++i;
        }
    }
    return -1;
}

static void backjump(int lv) {
    if ((int)lim.size() <= lv) return;
    int stop = lim[lv], pstop = plim[lv];
    lim.resize(lv); plim.resize(lv);
    while ((int)trail.size() > stop) { int a = var(trail.back()); val[a] = -1; rsn[a] = -1; trail.pop_back(); }
    while ((int)ptrail.size() > pstop) {
        PT t = ptrail.back(); ptrail.pop_back();
        if (t.kind == 0) out[t.a].pop_back(); else pi[t.a] = t.b;
    }
    qhead = (int)trail.size();
}

static vector<char> seen;
static void analyze(int ci, vector<int>& learnt, vector<int>& ante, int& bj) {
    learnt.clear(); ante.clear();
    int cur = (int)lim.size(), pending = 0;
    vector<int> toclear;
    auto visit = [&](int cid, int skipvar) {
        ante.push_back(cid);
        for (int l : C[cid].lits) {
            int a = var(l);
            if (a == skipvar || seen[a]) continue;
            seen[a] = 1; toclear.push_back(a);
            act[a] += inc_;
            if (lev[a] == cur) ++pending;
            else if (lev[a] > 0) learnt.push_back(l);
            else ante.push_back(-1 - a);   // level-0 literal: its reason chain (resolved later)
        }
    };
    visit(ci, -1);
    int idx = (int)trail.size() - 1, p = -1;
    while (true) {
        while (!seen[var(trail[idx])]) --idx;
        p = trail[idx--];
        --pending;
        if (pending == 0) break;
        visit(rsn[var(p)], var(p));
    }
    learnt.insert(learnt.begin(), negl(p));
    bj = 0;
    for (size_t k = 1; k < learnt.size(); ++k) bj = max(bj, lev[var(learnt[k])]);
    for (int a : toclear) seen[a] = 0;
    inc_ *= 1.05; if (inc_ > 1e100) { for (auto& x : act) x *= 1e-100; inc_ *= 1e-100; }
}

int main(int argc, char** argv) {
    // input: nv natoms ; atoms (x y c) ; nclauses ; each: orig n lits(+a / -a)
    FILE* f = argc > 1 ? fopen(argv[1], "r") : stdin;
    long long budget = argc > 2 ? atoll(argv[2]) : 20000000;
    int na, nc;
    if (fscanf(f, "%d %d", &nv, &na) != 2) return 2;
    atoms.resize(na + 1);
    for (int i = 1; i <= na; ++i) { if (fscanf(f, "%d %d %lld", &atoms[i].x, &atoms[i].y, &atoms[i].c) != 3) return 2; }
    if (fscanf(f, "%d", &nc) != 1) return 2;
    val.assign(na + 1, -1); lev.assign(na + 1, 0); rsn.assign(na + 1, -1); act.assign(na + 1, 0); phase.assign(na + 1, 1);
    seen.assign(na + 1, 0);
    watches.assign(2 * (na + 1), {});
    out.assign(nv, {}); pi.assign(nv, 0); par_lit.assign(nv, 0); par_node.assign(nv, 0); stamp.assign(nv, 0);
    vector<int> units;
    for (int i = 0; i < nc; ++i) {
        int orig, n; if (fscanf(f, "%d %d", &orig, &n) != 2) return 2;
        vector<int> L(n);
        for (int k = 0; k < n; ++k) { int s; if (fscanf(f, "%d", &s) != 1) return 2; L[k] = s > 0 ? 2 * s : 2 * (-s) + 1; }
        int id = add_clause(L, {}, orig, false);
        if (C[id].lits.size() == 1) units.push_back(id);
    }
    int conflict = -1;
    // initial units
    for (int id : units) {
        int l = C[id].lits[0];
        if (litval(l) == 0) { conflict = id; break; }
        if (litval(l) < 0) { int t = assign(l, id); if (t >= 0) { conflict = t; break; } }
    }
    long long restart_at = 100;
    while (true) {
        if (conflict < 0) conflict = propagate();
        if (conflict >= 0) {
            ++nconf;
            if (nconf > budget) { printf("BUDGET %lld\n", nconf); return 3; }
            if (lim.empty()) {
                // core: traverse antecedents from conflict
                vector<char> vis(C.size(), 0), avis(atoms.size(), 0);
                vector<int> st{conflict};
                for (int l : C[conflict].lits) st.push_back(-1 - var(l));
                vector<int> core;
                while (!st.empty()) {
                    int x = st.back(); st.pop_back();
                    if (x < 0) {
                        int a = -1 - x;
                        if (avis[a]) continue; avis[a] = 1;
                        if (rsn[a] >= 0) { st.push_back(rsn[a]); }
                        continue;
                    }
                    if (vis[x]) continue; vis[x] = 1;
                    if (C[x].orig >= 0) core.push_back(C[x].orig);
                    for (int y : C[x].ante) st.push_back(y);
                    for (int l : C[x].lits) st.push_back(-1 - var(l));
                }
                sort(core.begin(), core.end()); core.erase(unique(core.begin(), core.end()), core.end());
                printf("UNSAT conflicts %lld core %zu\n", nconf, core.size());
                for (int x : core) printf("%d ", x);
                printf("\n");
                return 0;
            }
            vector<int> learnt, ante; int bj;
            analyze(conflict, learnt, ante, bj);
            backjump(bj);
            int id = add_clause(learnt, ante, -1, false);
            // put the asserting literal first: it is learnt[0] after sort? ensure watches: re-watch
            Clause& c = C[id];
            // make sure the UIP literal (negl(p)) is watched and asserted
            int uip = learnt[0];
            auto it = find(c.lits.begin(), c.lits.end(), uip);
            swap(*it, c.lits[0]);
            if (c.lits.size() >= 2) {
                // second watch: highest level literal
                size_t best = 1;
                for (size_t k = 2; k < c.lits.size(); ++k) if (lev[var(c.lits[k])] > lev[var(c.lits[best])]) best = k;
                swap(c.lits[1], c.lits[best]);
            }
            // rebuild watches for this clause
            for (int w = 0; w < 2 && w < (int)c.lits.size(); ++w) {
                auto& ws = watches[c.lits[w]];
                if (find(ws.begin(), ws.end(), id) == ws.end()) ws.push_back(id);
            }
            // (add_clause watched the sorted first two; stale watches are harmless: propagate re-checks)
            conflict = -1;
            if (litval(c.lits[0]) < 0) { int t = assign(c.lits[0], id); if (t >= 0) conflict = t; }
            else if (litval(c.lits[0]) == 0) conflict = id;
            if (nconf >= restart_at && conflict < 0) { backjump(0); restart_at = nconf + 100 + nconf / 10; }
            continue;
        }
        // decide
        int best = -1; double ba = -1;
        for (int a = 1; a <= na; ++a) if (val[a] < 0 && act[a] > ba) { ba = act[a]; best = a; }
        if (best < 0) {
            int bad = 0;
            for (size_t ci = 0; ci < C.size(); ++ci) {
                bool ok = false; for (int l : C[ci].lits) if (litval(l) == 1) { ok = true; break; }
                if (!ok) ++bad;
            }
            printf("SAT conflicts %lld unsatisfied-clauses %d\n", nconf, bad);
            for (int v = 0; v < nv; ++v) printf("%d %lld\n", v, pi[v] - pi[0]);
            return 1;
        }
        lim.push_back((int)trail.size()); plim.push_back((int)ptrail.size());
        int l = phase[best] ? 2 * best : 2 * best + 1;
        int t = assign(l, -1);
        if (t >= 0) conflict = t;
    }
}
