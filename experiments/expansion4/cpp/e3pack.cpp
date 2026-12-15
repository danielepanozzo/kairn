// Untrusted (step E4 of README.md): write a certificate of cpp/e3sat.cpp in the compact form that
// proofs/theories/DlDecode.v decodes (the format is described there). Nothing here is trusted: what
// the decoder makes of the string is checked by proofs/theories/DlCheck.v, proved sound.
//   c++ -std=c++17 -O2 -o e3pack e3pack.cpp ; e3pack problem.txt cert.txt > data.txt
// Writes the string, 100 characters per line, on stdout; its size on stderr.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <set>
#include <string>
#include <vector>
using namespace std;
typedef uint64_t u64;

static const int P_KIND = 16384, P_SIGN0 = 16385, P_SIGN1 = 16386, NPROBS = 16400;

struct Enc {
    u64 low = 0;
    u64 range = (1u << 30) - 1;
    int cache = 0;
    u64 cache_size = 1;
    string out;
    vector<u64> pr = vector<u64>(NPROBS, 1024);
    void emit(int d) { out.push_back(char('0' + d)); }
    void shift_low() {
        if ((low & ((1u << 30) - 1)) < (63u << 24) || (low >> 30) != 0) {
            int carry = int(low >> 30);
            int temp = cache;
            do { emit((temp + carry) & 63); temp = 63; } while (--cache_size != 0);
            cache = int((low >> 24) & 63);
        }
        ++cache_size;
        low = (low & ((1u << 24) - 1)) << 6;
    }
    void bit(int i, int b) {
        u64 p = pr[i];
        u64 bound = (range >> 11) * p;
        if (!b) { range = bound; pr[i] = p + ((2048 - p) >> 5); }
        else { low += bound; range -= bound; pr[i] = p - (p >> 5); }
        while (range < (1u << 24)) { range <<= 6; shift_low(); }
    }
    void num(int ctx, u64 v) {
        u64 w = v + 1;
        int k = 63 - __builtin_clzll(w);
        if (k >= 40) { fprintf(stderr, "number too large\n"); exit(3); }
        for (int i = 0; i < k; ++i) bit(ctx * 2048 + i, 1);
        bit(ctx * 2048 + k, 0);
        for (int j = k; j >= 1; --j) bit(ctx * 2048 + 64 + k * 32 + j, int((w >> (j - 1)) & 1));
    }
    void flush() { for (int i = 0; i < 6; ++i) shift_low(); }
};

static int lit_of(int z) { return z > 0 ? 2 * z : 2 * (-z) + 1; }

int main(int argc, char** argv) {
    if (argc < 3) { fprintf(stderr, "usage: e3pack problem.txt cert.txt\n"); return 2; }
    FILE* f = fopen(argv[1], "r");
    if (!f) return 2;
    int nv, na;
    if (fscanf(f, "%d %d", &nv, &na) != 2) return 2;
    vector<int> ax(na + 1), ay(na + 1);
    for (int i = 1; i <= na; ++i) {
        long long c0, c1;
        if (fscanf(f, "%d %d %lld %lld", &ax[i], &ay[i], &c0, &c1) != 4) return 2;
    }
    fclose(f);
    // start and end nodes of the constraint of the negation of literal l (DlCheck.v, Theory)
    auto ends = [&](int l) { int a = l >> 1; return (l & 1) ? make_pair(ax[a], ay[a]) : make_pair(ay[a], ax[a]); };
    int maxv = 0;
    for (int i = 1; i <= na; ++i) maxv = max(maxv, max(ax[i], ay[i]));
    vector<vector<int>> byu(maxv + 1);
    for (int l = 2; l <= 2 * na + 1; ++l) byu[ends(l).first].push_back(l);   // increasing

    struct Step { bool t; vector<int> lits; };
    vector<Step> steps;
    set<vector<int>> seen_t;
    long long dropped = 0;
    FILE* g = fopen(argv[2], "r");
    if (!g) return 2;
    char kind[4];
    while (fscanf(g, "%3s", kind) == 1) {
        int sid, n;
        if (fscanf(g, "%d %d", &sid, &n) != 2) return 2;
        vector<int> cl(n);
        for (int& x : cl) if (fscanf(g, "%d", &x) != 1) return 2;
        int m;
        if (fscanf(g, "%d", &m) != 1) return 2;
        vector<int> rest(m);
        for (int& x : rest) if (fscanf(g, "%d", &x) != 1) return 2;
        if (kind[0] == 'T') {
            vector<int> key;
            for (int z : rest) key.push_back(lit_of(z));
            sort(key.begin(), key.end());
            if (!seen_t.insert(key).second) { ++dropped; continue; }
            Step s{true, {}};
            for (int z : rest) s.lits.push_back(lit_of(z));
            steps.push_back(s);
        } else {
            Step s{false, {}};
            for (int z : cl) s.lits.push_back(lit_of(z));
            sort(s.lits.begin(), s.lits.end());
            s.lits.erase(unique(s.lits.begin(), s.lits.end()), s.lits.end());
            steps.push_back(s);
        }
    }
    fclose(g);

    Enc e;
    e.num(0, steps.size());
    for (const Step& s : steps) {
        e.bit(P_KIND, s.t ? 1 : 0);
        if (s.t) {
            e.num(1, s.lits.size());
            e.num(3, s.lits[0]);
            for (size_t i = 1; i < s.lits.size(); ++i) {
                const vector<int>& nx = byu[ends(s.lits[i - 1]).second];
                auto it = find(nx.begin(), nx.end(), s.lits[i]);
                if (it == nx.end()) { fprintf(stderr, "not a path\n"); return 4; }
                e.num(4, it - nx.begin());
            }
            if (ends(s.lits.back()).second != ends(s.lits[0]).first) { fprintf(stderr, "not closed\n"); return 4; }
        } else {
            e.num(2, s.lits.size());
            int prev = 0;
            bool first = true;
            for (int l : s.lits) {
                e.num(first ? 5 : 6, (l >> 1) - prev);
                e.bit(first ? P_SIGN0 : P_SIGN1, l & 1);
                prev = l >> 1;
                first = false;
            }
        }
    }
    e.flush();
    for (size_t i = 0; i < e.out.size(); i += 100) printf("%s\n", e.out.substr(i, 100).c_str());
    fprintf(stderr, "steps %zu (theory duplicates dropped %lld) chars %zu\n", steps.size(), dropped, e.out.size());
    return 0;
}
