/* segcheck.c: check a two-symbol table segment by segment on S forms.
   For each n in [lo, hi], run from S(n) = state A on the first cell of
   1^(n + off) (blank tape around) until the first S form or halt, and
   report a segment whose S-form value is not one of T(n), T^2(n), ... up
   to the first halving result.  usage: segcheck SPEC off lo hi */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define W (1 << 22)
static unsigned char tape[W];
static int tw[8][2], td[8][2], tq[8][2], th[8][2];
static long long T(long long v) { return v % 2 ? (3 * v + 1) / 2 : v / 2; }
int main(int argc, char **argv) {
    const char *sp = argv[1]; int off = atoi(argv[2]); long lo = atol(argv[3]), hi = atol(argv[4]);
    int m = 0;
    for (const char *p = sp; *p; ) {
        for (int s = 0; s < 2; s++, p += 3) {
            th[m][s] = p[0] == '-' || p[2] == 'Z';
            if (!th[m][s]) { tw[m][s] = p[0] - '0'; td[m][s] = p[1] == 'R' ? 1 : -1; tq[m][s] = p[2] - 'A'; }
        }
        m++;
        if (*p == '_') p++;
    }
    long bad = 0; long long tot = 0;
    for (long n = lo; n <= hi; n++) {
        long long v = n, allowed[200]; int na = 0, M = n;
        for (;;) { int e = v % 2 == 0; v = T(v); allowed[na++] = v; if (v > M) M = v; if (e) break; }
        if (8LL * M + 100 > W) { printf("skip %ld (M=%d)\n", n, M); continue; }
        int o = W / 2; long b = n + off;
        memset(tape + o - 4 * M - 50, 0, 8 * M + 100);
        for (long i = 0; i < b; i++) tape[o + i] = 1;
        long pos = o; int q = 0; long ones = b; long long t;
        long res = -1;
        for (t = 1; t < 400LL * M * M + 100000; t++) {
            int s = tape[pos];
            if (th[q][s]) { res = -2; break; }
            int w = tw[q][s];
            ones += (s == 0 && w) - (s && !w);
            tape[pos] = w; pos += td[q][s]; q = tq[q][s];
            if (pos < o - 4 * M - 40 || pos > o + 4 * M + 40) { res = -3; break; }
            if (q == 0 && tape[pos] == 1 && tape[pos - 1] == 0 && tape[pos + ones] == 0) {
                long j = 0; while (tape[pos + j] == 1) j++;
                if (j == ones) { res = j - off; break; }
            }
        }
        tot += t;
        int ok = 0;
        for (int a = 0; a < na; a++) if (allowed[a] == res) ok = 1;
        if (res == -2 && n <= 2) ok = 1;
        if (!ok) { bad++; if (bad < 10) printf("n=%ld -> %ld after %lld steps\n", n, res, t); }
    }
    printf("%s off=%d n=%ld..%ld bad=%ld steps=%lld\n", sp, off, lo, hi, bad, tot);
    return 0;
}
