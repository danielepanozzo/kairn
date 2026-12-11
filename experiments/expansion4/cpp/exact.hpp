// The exact accumulator of the hardware checks (hw4.cpp, checkb.cpp): sums of numbers and of products
// of two numbers of binary32 or binary64, exactly, in fixed point. EXPERIMENT
// (experiments/expansion4/README.md).
#pragma once
#include <cmath>
#include <cstdint>
#include <cstring>
#include <limits>

// --- exact accumulation ---------------------------------------------------------------------------

struct Big {
    static constexpr int W = 72, OFF = 2300;
    uint64_t w[W];
    Big() { std::memset(w, 0, sizeof w); }
    void addbits(unsigned __int128 m, int pos, bool neg) {   // +- m 2^(pos - OFF), pos >= 0
        int q = pos / 64, r = pos % 64;
        const uint64_t parts[3] = {(uint64_t)(m << r), r ? (uint64_t)(m >> (64 - r)) : (uint64_t)(m >> 64),
                                   r ? (uint64_t)(m >> (128 - r)) : 0};
        if (!neg) {
            unsigned __int128 c = 0;
            for (int i = 0; q + i < W; ++i) {
                const unsigned __int128 s = (unsigned __int128)w[q + i] + (i < 3 ? parts[i] : 0) + c;
                w[q + i] = (uint64_t)s;
                c = s >> 64;
                if (i >= 2 && c == 0) break;
            }
        } else {
            uint64_t b = 0;
            for (int i = 0; q + i < W; ++i) {
                const uint64_t sub = i < 3 ? parts[i] : 0;
                const unsigned __int128 d = (unsigned __int128)w[q + i] - sub - b;
                w[q + i] = (uint64_t)d;
                b = (uint64_t)(d >> 64) ? 1 : 0;
                if (i >= 2 && b == 0) break;
            }
        }
    }
    template <class T>
    static void decompose(T v, uint64_t& m, int& e) {   // |v| = m 2^e, v finite
        int ex;
        const T f = std::frexp(std::fabs(v), &ex);   // f in [1/2, 1)
        const int P = std::numeric_limits<T>::digits;
        m = (uint64_t)std::ldexp(f, P);
        e = ex - P;
    }
    template <class T>
    void add(T v, bool neg = false) {
        if (v == 0) return;
        uint64_t m;
        int e;
        decompose(v, m, e);
        addbits(m, e + OFF, neg != (v < 0));
    }
    template <class T>
    void add_prod(T a, T b, bool neg = false) {
        if (a == 0 || b == 0) return;
        uint64_t ma, mb;
        int ea, eb;
        decompose(a, ma, ea);
        decompose(b, mb, eb);
        addbits((unsigned __int128)ma * mb, ea + eb + OFF, neg != ((a < 0) != (b < 0)));
    }
    bool negative() const { return w[W - 1] >> 63; }
    bool zero() const {
        for (int i = 0; i < W; ++i)
            if (w[i]) return false;
        return true;
    }
    // |value| as a long double (its leading 64 bits)
    long double mag() const {
        uint64_t a[W];
        std::memcpy(a, w, sizeof a);
        if (negative()) {
            uint64_t c = 1;
            for (int i = 0; i < W; ++i) {
                const unsigned __int128 s = (unsigned __int128)(~a[i]) + c;
                a[i] = (uint64_t)s;
                c = (uint64_t)(s >> 64);
            }
        }
        int top = W - 1;
        while (top >= 0 && a[top] == 0) --top;
        if (top < 0) return 0;
        long double r = std::ldexp((long double)a[top], 64 * top - OFF);
        if (top > 0) r += std::ldexp((long double)a[top - 1], 64 * (top - 1) - OFF);
        return r;
    }
};

