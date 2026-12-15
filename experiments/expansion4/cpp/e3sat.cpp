// EXPERIMENT (step E3), untrusted: CDCL(T) for integer difference logic with constants c0 + c1 p,
// decided for all large p (weights compared lexicographically: c1 first). On UNSAT writes a certificate (theory steps with their cycle,
// RUP steps with LRAT-style hints) and the least pmin for which every theory step is valid. The
// certificate is checked in Rocq (rocq/E3Dl.v, now proofs/theories/DlCheck.v); nothing here is trusted.
//   c++ -std=c++17 -O2 -o e3sat e3sat.cpp ; e3sat problem.txt [cert.txt] [budget]
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
using namespace std;
typedef long long ll;
struct W { ll a, b; };   // a: coefficient of p, b: constant; value b + a p, p -> infinity
static inline bool operator<(W x, W y) { return x.a != y.a ? x.a < y.a : x.b < y.b; }
static inline bool operator<=(W x, W y) { return !(y < x); }
static inline W operator+(W x, W y) { return {x.a + y.a, x.b + y.b}; }
struct Atom { int x, y; ll c0, c1; };
static vector<Atom> atoms;
static int nv;
static inline int var(int l) { return l >> 1; }
static inline int negl(int l) { return l ^ 1; }
static inline int ext(int l) { return (l & 1) ? -var(l) : var(l); }   // to file literal
// asserted literal as edge: atom x - y <= c : y -> x weight c ; negation: y - x <= -c-1 : x -> y
static inline void edge_of(int l, int& from, int& to, W& w) {
    const Atom& a = atoms[var(l)];
    if (!(l & 1)) { from = a.y; to = a.x; w = {a.c1, a.c0}; }
    else { from = a.x; to = a.y; w = {-a.c1, -a.c0 - 1}; }
}
struct Clause { vector<int> lits; int kind; vector<int> hints; vector<int> cyc; int ext_id; };
// kind 0 original, 1 learnt (hints = clause ids), 2 theory (cyc = clause literals in cycle order)
static vector<Clause> C;
static vector<signed char> val;
static vector<int> lev, rsn, tpos;
static vector<int> trail, lim;
static vector<vector<int>> watches;
static vector<double> act; static double inc_ = 1;
static vector<signed char> phase;
struct E { int to; W w; int lit; };
static vector<vector<E>> out;
static vector<W> pi;
struct PT { int kind; int a; W b; };
static vector<PT> ptrail;
static vector<int> plim;
static long long nconf = 0;
static inline int litval(int l) { int v = val[var(l)]; if (v < 0) return -1; return (l & 1) ? !v : v; }
static vector<int> par_lit, par_node;

static bool theory_add(int l, vector<int>& cyc) {
    int from, to; W w; edge_of(l, from, to, w);
    out[from].push_back({to, w, l});
    ptrail.push_back({0, from, {0, 0}});
    if (pi[to] <= pi[from] + w) return true;
    par_node[to] = from; par_lit[to] = l;
    ptrail.push_back({1, to, pi[to]});
    pi[to] = pi[from] + w;
    vector<int> st{to};
    while (!st.empty()) {
        int u = st.back(); st.pop_back();
        W pu = pi[u];
        for (const E& e : out[u]) {
            if (pu + e.w < pi[e.to]) {
                if (e.to == from) {
                    cyc.clear(); cyc.push_back(e.lit);
                    int cur = u;
                    while (cur != to) { cyc.push_back(par_lit[cur]); cur = par_node[cur]; }
                    cyc.push_back(l);
                    return false;
                }
                ptrail.push_back({1, e.to, pi[e.to]});
                pi[e.to] = pu + e.w;
                par_node[e.to] = u; par_lit[e.to] = e.lit;
                st.push_back(e.to);
            }
        }
    }
    return true;
}

static int add_clause(vector<int> lits, int kind) {
    sort(lits.begin(), lits.end()); lits.erase(unique(lits.begin(), lits.end()), lits.end());
    C.push_back({lits, kind, {}, {}, -1});
    int id = (int)C.size() - 1;
    if (lits.size() >= 1) watches[lits[0]].push_back(id);
    if (lits.size() >= 2) watches[lits[1]].push_back(id);
    return id;
}

static int assign(int l, int r) {
    int a = var(l);
    val[a] = (l & 1) ? 0 : 1; lev[a] = (int)lim.size(); rsn[a] = r; phase[a] = val[a];
    tpos[a] = (int)trail.size();
    trail.push_back(l);
    vector<int> cyc;
    if (!theory_add(l, cyc)) {
        vector<int> cl; for (int x : cyc) cl.push_back(negl(x));
        int id = add_clause(cl, 2);
        C[id].cyc = cl;   // order of the cycle (as constraints: negations of these literals)
        return id;
    }
    return -1;
}

static int qhead = 0;
static int propagate() {
    while (qhead < (int)trail.size()) {
        int l = trail[qhead++];
        int fl = negl(l);
        vector<int>& ws = watches[fl];
        for (size_t i = 0; i < ws.size();) {
            int ci = ws[i];
            vector<int>& L = C[ci].lits;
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

// hints for a clause derived from conflict clause ci: reasons of the given current-level vars and of all
// level-0 vars reached, in trail order, then the conflict clause.
static vector<char> seen0;
static vector<int> unit_id;
// a clause id of the unit clause of the level-0 literal of var a (derived by RUP once, memoized)
static int unit_of(int a) {
    if (unit_id[a] >= 0) return unit_id[a];
    int r = rsn[a];
    if (C[r].lits.size() == 1) { unit_id[a] = r; return r; }
    vector<int> others;
    for (int l : C[r].lits) if (var(l) != a) others.push_back(var(l));
    vector<int> hints;
    for (int b : others) hints.push_back(unit_of(b));
    hints.push_back(r);
    int l = val[a] ? (a << 1) : ((a << 1) | 1);
    C.push_back({{l}, 1, hints, {}, -1});
    unit_id[a] = (int)C.size() - 1;
    return unit_id[a];
}
static void level0_close(vector<int>& vars0) {
    for (size_t k = 0; k < vars0.size(); ++k) {
        int r = rsn[vars0[k]];
        if (r < 0) continue;
        for (int l : C[r].lits) { int a = var(l); if (lev[a] == 0 && !seen0[a]) { seen0[a] = 1; vars0.push_back(a); } }
    }
}

static vector<char> seen;
static vector<char> red_; static vector<int> redl_;
static void analyze(int ci, vector<int>& learnt, vector<int>& hints, int& bj) {
    learnt.clear(); hints.clear();
    int cur = (int)lim.size(), pending = 0;
    vector<int> toclear, resolved, vars0;
    auto visit = [&](int cid, int skipvar) {
        for (int l : C[cid].lits) {
            int a = var(l);
            if (a == skipvar || seen[a]) continue;
            seen[a] = 1; toclear.push_back(a);
            act[a] += inc_;
            if (lev[a] == cur) ++pending;
            else if (lev[a] > 0) learnt.push_back(l);
            else if (!seen0[a]) { seen0[a] = 1; vars0.push_back(a); }
        }
    };
    visit(ci, -1);
    int idx = (int)trail.size() - 1, p = -1;
    while (true) {
        while (!seen[var(trail[idx])]) --idx;
        p = trail[idx--];
        --pending;
        if (pending == 0) break;
        resolved.push_back(var(p));
        visit(rsn[var(p)], var(p));
    }
    learnt.insert(learnt.begin(), negl(p));
    // recursive minimization: drop a literal whose reason's other literals are in the clause, at level 0,
    // or themselves droppable; the reasons used become hints (in trail order, with the others)
    vector<int> extra;
    {
        vector<int> keep{learnt[0]};
        for (size_t k = 1; k < learnt.size(); ++k) {
            int a = var(learnt[k]);
            if (rsn[a] < 0) { keep.push_back(learnt[k]); continue; }
            // DFS
            vector<int> stack{a}, visited;
            bool ok = true;
            while (!stack.empty() && ok) {
                int b = stack.back(); stack.pop_back();
                for (int m : C[rsn[b]].lits) {
                    int d = var(m);
                    if (d == b || seen[d] || red_[d] == 1) continue;
                    if (lev[d] == 0) { if (!seen0[d]) { seen0[d] = 1; vars0.push_back(d); } continue; }
                    if (rsn[d] < 0 || red_[d] == 2) { ok = false; break; }
                    red_[d] = 1; visited.push_back(d); stack.push_back(d);
                }
            }
            if (ok) { extra.push_back(a); for (int d : visited) { extra.push_back(d); redl_.push_back(d); } }
            else { keep.push_back(learnt[k]); for (int d : visited) { red_[d] = 2; redl_.push_back(d); } red_[a] = 2; redl_.push_back(a); }
        }
        learnt = keep;
    }
    bj = 0;
    for (size_t k = 1; k < learnt.size(); ++k) bj = max(bj, lev[var(learnt[k])]);
    vector<int> all = resolved;
    all.insert(all.end(), extra.begin(), extra.end());
    sort(all.begin(), all.end()); all.erase(unique(all.begin(), all.end()), all.end());
    sort(all.begin(), all.end(), [](int x, int y) { return tpos[x] < tpos[y]; });
    sort(vars0.begin(), vars0.end(), [](int x, int y) { return tpos[x] < tpos[y]; });
    for (int a : vars0) hints.push_back(unit_of(a));
    for (int a : all) if (rsn[a] >= 0) hints.push_back(rsn[a]);
    hints.push_back(ci);
    for (int a : vars0) seen0[a] = 0;
    for (int a : toclear) seen[a] = 0;
    for (int a : redl_) red_[a] = 0; redl_.clear();
    inc_ *= 1.05; if (inc_ > 1e100) { for (auto& x : act) x *= 1e-100; inc_ *= 1e-100; }
}

int main(int argc, char** argv) {
    FILE* f = fopen(argv[1], "r");
    const char* certpath = argc > 2 ? argv[2] : nullptr;
    long long budget = argc > 3 ? atoll(argv[3]) : 5000000;
    int na, nc;
    if (fscanf(f, "%d %d", &nv, &na) != 2) return 2;
    atoms.resize(na + 1);
    for (int i = 1; i <= na; ++i) if (fscanf(f, "%d %d %lld %lld", &atoms[i].x, &atoms[i].y, &atoms[i].c0, &atoms[i].c1) != 4) return 2;
    if (fscanf(f, "%d", &nc) != 1) return 2;
    val.assign(na + 1, -1); lev.assign(na + 1, 0); rsn.assign(na + 1, -1); tpos.assign(na + 1, 0);
    act.assign(na + 1, 0); phase.assign(na + 1, 1); seen.assign(na + 1, 0); red_.assign(na + 1, 0); seen0.assign(na + 1, 0); unit_id.assign(na + 1, -1);
    watches.assign(2 * (na + 1), {});
    out.assign(nv, {}); pi.assign(nv, {0, 0}); par_lit.assign(nv, 0); par_node.assign(nv, 0);
    vector<int> units;
    for (int i = 0; i < nc; ++i) {
        int n; if (fscanf(f, "%d", &n) != 1) return 2;
        vector<int> L(n);
        for (int k = 0; k < n; ++k) { int s; if (fscanf(f, "%d", &s) != 1) return 2; L[k] = s > 0 ? 2 * s : 2 * (-s) + 1; }
        int id = add_clause(L, 0);
        C[id].ext_id = i + 1;
        if (C[id].lits.size() == 1) units.push_back(id);
        if (C[id].lits.empty()) { printf("UNSAT trivially\n"); return 0; }
    }
    int conflict = -1;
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
                // final: empty clause from the level-0 conflict
                vector<int> vars0;
                for (int l : C[conflict].lits) { int a = var(l); if (!seen0[a]) { seen0[a] = 1; vars0.push_back(a); } }
                sort(vars0.begin(), vars0.end(), [](int x, int y) { return tpos[x] < tpos[y]; });
                vector<int> hints;
                for (int a : vars0) hints.push_back(unit_of(a));
                hints.push_back(conflict);
                C.push_back({{}, 1, hints, {}, -1});
                int fin = (int)C.size() - 1;
                // keep only needed steps
                vector<char> need(C.size(), 0);
                vector<int> st{fin};
                while (!st.empty()) {
                    int x = st.back(); st.pop_back();
                    if (need[x]) continue; need[x] = 1;
                    for (int h : C[x].hints) st.push_back(h);
                }
                int next = nc + 1, nth = 0, nrup = 0; ll pmin = 2;
                FILE* g = certpath ? fopen(certpath, "w") : nullptr;
                for (size_t x = 0; x < C.size(); ++x) {
                    if (!need[x] || C[x].kind == 0) continue;
                    C[x].ext_id = next++;
                    if (C[x].kind == 2) {
                        ++nth;
                        // check the cycle and its threshold
                        ll A = 0, B = 0;
                        for (int l : C[x].cyc) { int fr, to; W w; edge_of(negl(l), fr, to, w); A += w.a; B += w.b; }
                        if (A > 0) { fprintf(stderr, "bad cycle slope\n"); return 5; }
                        // need B + A p < 0 for p >= pmin
                        ll need_p = pmin;
                        if (A == 0) { if (B >= 0) { fprintf(stderr, "bad cycle\n"); return 5; } }
                        else { while (B + A * need_p >= 0) ++need_p; }
                        pmin = max(pmin, need_p);
                        if (g) {
                            fprintf(g, "T %d %zu", C[x].ext_id, C[x].lits.size());
                            for (int l : C[x].lits) fprintf(g, " %d", ext(l));
                            fprintf(g, " %zu", C[x].cyc.size());
                            for (int l : C[x].cyc) fprintf(g, " %d", ext(l));
                            fprintf(g, "\n");
                        }
                    } else {
                        ++nrup;
                        if (g) {
                            fprintf(g, "R %d %zu", C[x].ext_id, C[x].lits.size());
                            for (int l : C[x].lits) fprintf(g, " %d", ext(l));
                            fprintf(g, " %zu", C[x].hints.size());
                            for (int h : C[x].hints) fprintf(g, " %d", C[h].ext_id);
                            fprintf(g, "\n");
                        }
                    }
                }
                if (g) fclose(g);
                int norig = 0; for (size_t x = 0; x < C.size(); ++x) if (need[x] && C[x].kind == 0) ++norig;
                printf("UNSAT conflicts %lld theory %d rup %d orig-used %d pmin %lld\n", nconf, nth, nrup, norig, pmin);
                return 0;
            }
            vector<int> learnt, hints; int bj;
            analyze(conflict, learnt, hints, bj);
            backjump(bj);
            int uip = learnt[0];
            int id = add_clause(learnt, 1);
            C[id].hints = hints;
            Clause& c = C[id];
            auto it = find(c.lits.begin(), c.lits.end(), uip);
            swap(*it, c.lits[0]);
            if (c.lits.size() >= 2) {
                size_t best = 1;
                for (size_t k = 2; k < c.lits.size(); ++k) if (lev[var(c.lits[k])] > lev[var(c.lits[best])]) best = k;
                swap(c.lits[1], c.lits[best]);
            }
            for (int w = 0; w < 2 && w < (int)c.lits.size(); ++w) {
                auto& ws = watches[c.lits[w]];
                if (find(ws.begin(), ws.end(), id) == ws.end()) ws.push_back(id);
            }
            conflict = -1;
            if (litval(c.lits[0]) < 0) { int t = assign(c.lits[0], id); if (t >= 0) conflict = t; }
            else if (litval(c.lits[0]) == 0) conflict = id;
            if (nconf >= restart_at && conflict < 0) { backjump(0); restart_at = nconf + 100 + nconf / 10; }
            continue;
        }
        int best = -1; double ba = -1;
        for (int a = 1; a <= na; ++a) if (val[a] < 0 && act[a] > ba) { ba = act[a]; best = a; }
        if (best < 0) {
            int bad = 0;
            for (size_t ci = 0; ci < C.size(); ++ci) {
                if (C[ci].kind != 0) continue;
                bool ok = false; for (int l : C[ci].lits) if (litval(l) == 1) { ok = true; break; }
                if (!ok) ++bad;
            }
            printf("SAT conflicts %lld unsatisfied-clauses %d\n", nconf, bad);
            if (certpath) {
                FILE* g = fopen(certpath, "w");
                for (int v = 0; v < nv; ++v) fprintf(g, "%d %lld %lld\n", v, pi[v].a - pi[0].a, pi[v].b - pi[0].b);
                fclose(g);
            }
            return 1;
        }
        lim.push_back((int)trail.size()); plim.push_back((int)ptrail.size());
        int l = phase[best] ? 2 * best : 2 * best + 1;
        int t = assign(l, -1);
        if (t >= 0) conflict = t;
    }
}
