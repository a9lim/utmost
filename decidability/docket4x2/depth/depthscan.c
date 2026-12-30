#include <stdio.h>
#include <stdlib.h>
#include <string.h>
// generic reflected 4x2 TM excursion depth, exhaustive over words of length L ending in 1.
// table: W[q][s], M[q][s] (+1/-1), N[q][s] (next, -1 = halt). states A=0 B=1 C=2 D=3.
int W[4][2], M[4][2], N[4][2];
static unsigned char f[8192];
int ent[4]; int nent;
int run(unsigned long w, int L, int q, long *steps, long maxsteps) {
    memset(f, 0, L + 200);
    for (int i = 0; i < L; i++) f[i + 1] = (w >> i) & 1;
    int pos = 1, far = 1;
    for (long n = 0; n < maxsteps; n++) {
        int s = f[pos];
        if (N[q][s] < 0) { *steps = n; return far - L; }
        if (pos > far) far = pos;
        f[pos] = W[q][s]; pos += M[q][s]; q = N[q][s];
        if (pos < 1) { *steps = n; return far - L; }
        if (pos >= L + 190) { *steps = n; return 5000; }
    }
    *steps = maxsteps; return 9999;
}
void parse(const char *spec) {
    // e.g. ---0RB_1LC0RD_0LB1LB_1RB0RA
    int q = 0, s = 0; const char *p = spec;
    while (*p) {
        if (*p == '_') { q++; s = 0; p++; continue; }
        if (p[0] == '-') { N[q][s] = -1; }
        else { W[q][s] = p[0] - '0'; M[q][s] = p[1] == 'R' ? 1 : -1; N[q][s] = p[2] - 'A'; }
        p += 3; s++;
    }
}
int main(int argc, char **argv) {
    parse(argv[1]); int L0 = atoi(argv[2]), L1 = atoi(argv[3]);
    // entry states: those entered by a right move
    int isent[4] = {0};
    for (int q = 0; q < 4; q++) for (int s = 0; s < 2; s++) if (N[q][s] >= 0 && M[q][s] == 1) isent[N[q][s]] = 1;
    for (int L = L0; L <= L1; L++) {
        int best = -1000; unsigned long bw = 0; int bx = 0; long maxs = 0;
        for (unsigned long w = 1UL << (L - 1); w < (1UL << L); w++) {
            for (int X = 0; X < 4; X++) {
                if (!isent[X]) continue;
                long st = 0; int d = run(w, L, X, &st, 10000000L);
                if (st > maxs) maxs = st;
                if (d > best) { best = d; bw = w; bx = X; }
            }
        }
        printf("L=%d max overshoot %d (word ", L, best);
        for (int i = 0; i < L; i++) putchar('0' + ((bw >> i) & 1));
        printf(" entry %c) max steps %ld\n", "ABCD"[bx], maxs);
        fflush(stdout);
    }
}
