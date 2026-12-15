// Step E2: the last gates of add44. After S24 (FS a b) and S26 (FS b c), how often the second limb
// moves (bv8 != bv7), and whether it ever does so from a tie (|bv7| = ulp(av4)/2); the same for the
// third limb; whether S28, S30 and S31 change anything.
//   e2tail P N [G [seed]]     (c++ -std=c++20 -O2 -o e2tail e2tail.cpp)
#include "e2net.hpp"
int main(int argc, char** argv) {
    P = atoi(argv[1]); long long N = atoll(argv[2]); G = argc > 3 ? atoi(argv[3]) : 3; R.seed(argc > 4 ? atoll(argv[4]) : 1);
    Reg r[32]; bool fse[31]; I dr[4];
    long long cases=0, b8ne=0, b8ne_tie=0, c10ne=0, c10ne_tie=0, b7tie=0, c9tie=0, s28noop=0, s30noop=0, s31noop=0;
    long long b8exact=0;
    for (long long n = 0; n < N; ++n) {
        I x[4], y[4]; gen(x, y);
        if (!normalized(x) || !normalized(y)) continue;
        ++cases; run(x, y, r, fse, dr);
        // after S24 (t=24): a=av4, b=bv7 ; after S26: b=bv8, c=cv9 ; after S27: d=dv9; after S29: c=cv10
        I av4 = r[24][0], bv7 = r[24][1], bv8 = r[26][1], cv8 = r[25][2], cv9 = r[26][2], dv9 = r[27][3], cv10 = r[29][2];
        bool tie7 = av4 != 0 && 2*absI(bv7) == ulp(av4);
        b7tie += tie7;
        if (bv8 != bv7) { ++b8ne; b8ne_tie += tie7; b8exact += (bv8 == bv7 + cv8); }
        bool tie9 = bv8 != 0 && 2*absI(cv9) == ulp(bv8);
        c9tie += tie9;
        if (cv10 != cv9) { ++c10ne; c10ne_tie += tie9; }
        s28noop += (r[28][0] == r[27][0] && r[28][1] == r[27][1]);
        s30noop += (r[30][1] == r[29][1] && r[30][2] == r[29][2]);
        s31noop += (r[31][2] == r[30][2] && r[31][3] == r[30][3]);
    }
    printf("cases %lld | bv7 tie %lld | bv8!=bv7 %lld (with bv7 tie %lld, bv8 exact sum %lld) | cv9 tie %lld | cv10!=cv9 %lld (with tie %lld) | S28 noop %lld S30 noop %lld S31 noop %lld\n",
      cases, b7tie, b8ne, b8ne_tie, b8exact, c9tie, c10ne, c10ne_tie, s28noop, s30noop, s31noop);
}
