// The classes of operands of experiments/upward4/tests/check.cpp, copied from its main (commit
// 6fe21c53) for fallback_study.cpp, which includes this file inside its own main. Keep in step by hand
// if the checks' classes change; nothing else depends on it.
    auto mix = [](Rng& g, int kmin, int kmax) { return interval4(g, g.range(0, 4), kmin, kmax, g.range(20, 200), g.range(0, 4)); };
    auto num = [](Rng& g, int kmin, int kmax) {
        const int k = g.range(0, 9);
        if (k == 0) return 0.0;
        if (k == 1) return std::ldexp(1.0, g.range(kmin, kmax));
        return number4(g, kmin, kmax, 0).a[0];
    };
    // The benchmark's operands: two-limb intervals of half-width 2^-80, converted exactly.
    auto bench_like = [](Rng& g) {
        const Q4 c = number4(g, -8, 8, 0);
        Exact cv;
        cv.add(c.a[0]);
        cv.add(c.a[1]);
        const double w = std::fabs(c.a[0]) * std::ldexp(0.5 + 0.5 * g.unit(), -80);
        Exact lo = cv, hi = cv;
        lo.sub(w);
        hi.add(w);
        return make(lo, hi);
    };
    // A pair of the classes of far magnitudes: x at 2^k, y at 2^(k - d).
    auto gap_pair = [](Rng& g, I4& x, I4& y, double& t, int dmin, int dmax) {
        const int k = g.range(-30, 30), d = g.range(dmin, dmax);
        x = interval4(g, g.range(0, 4), k, k, g.range(20, 200), g.range(0, 4));
        y = interval4(g, g.range(0, 4), k - d, k - d, g.range(20, 200), g.range(0, 4));
        const bool swapped = (g.next() & 1) != 0;
        if (swapped) std::swap(x, y);
        t = std::ldexp(1.0 + g.unit(), swapped ? k : k - d) * ((g.next() & 1) ? 1 : -1);
    };
    // The sign of an interval's midpoint side: +1 when it has a positive upper bound and a lower bound
    // not below -upper (as a value), else -1; negated(x) = -x.
    auto sgn_of = [](const I4& x) {
        Exact e;
        add_q(e, x.u);
        add_q(e, x.n, true);   // U + (-N) = hi + lo
        return e.sign() >= 0 ? 1 : -1;
    };
    auto negated = [](const I4& x) { return I4{x.n, x.u}; };
    struct Cls {
        const char* name;
        std::function<void(Rng&, I4&, I4&, double&)> make;
        bool chained;
    };
    const std::vector<Cls> classes = {
        {"as the benchmark (two limbs, 2^-80, 2^+-8)", [&](Rng& g, I4& x, I4& y, double& t) {
             x = bench_like(g);
             y = bench_like(g);
             t = num(g, -8, 8);
         }, false},
        {"points, 2^+-60", [&](Rng& g, I4& x, I4& y, double& t) {
             x = interval4(g, 3, -60, 60, 0, 0);
             y = interval4(g, 3, -60, 60, 0, 0);
             t = num(g, -60, 60);
         }, false},
        {"narrow 2^-20..2^-200, 2^+-60", [&](Rng& g, I4& x, I4& y, double& t) {
             x = interval4(g, 0, -60, 60, g.range(20, 200), 0);
             y = interval4(g, 0, -60, 60, g.range(20, 200), 0);
             t = num(g, -60, 60);
         }, false},
        {"wide (unrelated bounds), 2^+-60", [&](Rng& g, I4& x, I4& y, double& t) {
             x = interval4(g, 1, -60, 60, 0, 0);
             y = interval4(g, 1, -60, 60, 0, 0);
             t = num(g, -60, 60);
         }, false},
        {"around zero, 2^+-60", [&](Rng& g, I4& x, I4& y, double& t) {
             x = interval4(g, 2, -60, 60, 0, 0);
             y = g.range(0, 1) ? interval4(g, 2, -60, 60, 0, 0) : mix(g, -60, 60);
             t = num(g, -60, 60);
         }, false},
        {"zeros (a bound 0, [0, 0])", [&](Rng& g, I4& x, I4& y, double& t) {
             x = interval4(g, g.range(4, 5), -60, 60, 0, 0);
             y = g.range(0, 1) ? interval4(g, g.range(4, 5), -60, 60, 0, 0) : mix(g, -60, 60);
             t = num(g, -60, 60);
         }, false},
        {"any kind, 2^+-500", [&](Rng& g, I4& x, I4& y, double& t) {
             x = mix(g, -500, 500);
             y = mix(g, -500, 500);
             t = num(g, -500, 500);
         }, false},
        {"tiny (later limbs underflow), 2^-1074..2^-800", [&](Rng& g, I4& x, I4& y, double& t) {
             x = mix(g, -1074, -800);
             y = g.range(0, 1) ? mix(g, -1074, -800) : mix(g, -200, 200);
             t = num(g, -600, 0);
         }, false},
        {"huge (near overflow), 2^900..2^1023", [&](Rng& g, I4& x, I4& y, double& t) {
             x = mix(g, 900, 1023);
             y = g.range(0, 1) ? mix(g, 900, 1023) : mix(g, -200, 200);
             t = num(g, 0, 600);
         }, false},
        {"cancellation (y near -x, 30..210 bits)", [&](Rng& g, I4& x, I4& y, double& t) {
             x = mix(g, -8, 8);
             // y: -x moved by a relative 2^-j, its bounds made from x's exactly.
             const Res r = res_of(x);
             const int j = g.range(30, 210);
             Exact lo, hi;
             add_q(lo, r.hi.q, true);   // -hi
             add_q(hi, r.lo.q, true);   // -lo
             const double d = g.range(0, 3) == 0 ? 0.0 : (g.unit() - 0.5) * std::ldexp(std::fabs(x.u.a[0]) + std::fabs(x.n.a[0]), -j);
             lo.add(d);
             hi.add(d);
             hi.add(std::fabs(d) * g.unit());
             y = make(lo, hi);
             t = -x.u.a[0];
         }, false},
        {"limbs with gaps (a later limb far below), 2^+-60", [&](Rng& g, I4& x, I4& y, double& t) {
             x = interval4(g, g.range(0, 3), -60, 60, g.range(20, 200), g.range(1, 4));
             y = interval4(g, g.range(0, 3), -60, 60, g.range(20, 200), g.range(1, 4));
             t = num(g, -60, 60);
         }, false},
        {"magnitudes apart (y up to 2^-300 of x)", [&](Rng& g, I4& x, I4& y, double& t) {
             const int k = g.range(-30, 30), d = g.range(0, 300);
             x = interval4(g, g.range(0, 3), k, k, g.range(20, 200), g.range(0, 4));
             y = interval4(g, g.range(0, 3), k - d, k - d, g.range(20, 200), g.range(0, 4));
             if (g.next() & 1) std::swap(x, y);
             t = std::ldexp(1.0 + g.unit(), k - d) * ((g.next() & 1) ? 1 : -1);
         }, false},
        {"results of earlier operations", [&](Rng& g, I4& x, I4& y, double& t) {
             x = mix(g, -30, 30);
             y = mix(g, -30, 30);
             t = num(g, -30, 30);
         }, true},
        // The classes of the sums of far magnitudes (2026-11-28): y's first limbs 2^-d of x's (d from
        // dmin to dmax), every kind but [0, 0], signs random, x and y swapped at random; t of the smaller
        // magnitude when x is the larger, of the larger otherwise.
        {"gap 2^-20", [&](Rng& g, I4& x, I4& y, double& t) { gap_pair(g, x, y, t, 20, 20); }, false},
        {"gap 2^-40", [&](Rng& g, I4& x, I4& y, double& t) { gap_pair(g, x, y, t, 40, 40); }, false},
        {"gap 2^-50..2^-56", [&](Rng& g, I4& x, I4& y, double& t) { gap_pair(g, x, y, t, 50, 56); }, false},
        {"gap 2^-60", [&](Rng& g, I4& x, I4& y, double& t) { gap_pair(g, x, y, t, 60, 60); }, false},
        {"gap 2^-100", [&](Rng& g, I4& x, I4& y, double& t) { gap_pair(g, x, y, t, 100, 100); }, false},
        {"gap 2^-300", [&](Rng& g, I4& x, I4& y, double& t) { gap_pair(g, x, y, t, 300, 300); }, false},
        {"gap 2^-0..2^-1000, x > 0 > y", [&](Rng& g, I4& x, I4& y, double& t) {
             gap_pair(g, x, y, t, 0, 1000);
             if (sgn_of(x) < 0) x = negated(x);
             if (sgn_of(y) > 0) y = negated(y);
         }, false},
        {"partial cancellation (y near -x, 1..48 bits)", [&](Rng& g, I4& x, I4& y, double& t) {
             x = mix(g, -30, 30);
             const Res r = res_of(x);
             const int j = g.range(1, 48);
             Exact lo, hi;
             add_q(lo, r.hi.q, true);
             add_q(hi, r.lo.q, true);
             const double d = (g.unit() - 0.5) * std::ldexp(std::fabs(x.u.a[0]) + std::fabs(x.n.a[0]), -j);
             lo.add(d);
             hi.add(d);
             hi.add(std::fabs(d) * g.unit());
             y = make(lo, hi);
             t = -x.u.a[0] * (1 + std::ldexp(g.unit(), -g.range(1, 48)));
         }, false},
    };
