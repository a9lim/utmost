#include <stdio.h>
#include <stdlib.h>
#include <string.h>
// Excursion depth scan for a 4x2 table with the frontier on the right (wall at cell 0, word at
// cells 1..L ending in 1, entry = states a right move enters, head on cell 1).
// Depth = farthest cell of a non-halting configuration, minus L, over runs that halt or come
// back to the wall. Runs that reach L+CAP are counted as leaving, runs over the step cap as long.
// usage: tmw TABLE L0 L1 [no000]
int W[4][2], M[4][2], N[4][2]; int GLIDER = -1;
#define CAP 400
static unsigned char f[8192];
int run(unsigned long w, int L, int q, long *steps, int *kind) {
    memset(f, 0, L + CAP + 8);
    for (int i = 0; i < L; i++) f[i + 1] = (w >> i) & 1;
    int pos = 1, far = 1, hi = L;
    for (long n = 0; n < 2000000L; n++) {
        int s = f[pos];
        if (GLIDER >= 0 && q == GLIDER && pos > hi) { *steps = n; *kind = 2; return far - L; }
        if (N[q][s] < 0) { *steps = n; *kind = 0; return far - L; }
        if (pos > far) far = pos;
        f[pos] = W[q][s]; if (W[q][s] && pos > hi) hi = pos; pos += M[q][s]; q = N[q][s];
        if (pos < 1) { *steps = n; *kind = 1; return far - L; }
        if (pos >= L + CAP) { *steps = n; *kind = 2; return far - L; }
    }
    *kind = 3; return far - L;
}
void parse(const char *p) {
    int q = 0, s = 0;
    while (*p) {
        if (*p == '_') { q++; s = 0; p++; continue; }
        if (p[0] == '-') N[q][s] = -1;
        else { W[q][s] = p[0] - '0'; M[q][s] = p[1] == 'R' ? 1 : -1; N[q][s] = p[2] - 'A'; }
        p += 3; s++;
    }
}
int main(int argc, char **argv) {
    parse(argv[1]); if (getenv("GLIDER")) GLIDER = atoi(getenv("GLIDER")); int L0 = atoi(argv[2]), L1 = atoi(argv[3]); int no000 = argc > 4;
    int isent[4] = {0};
    for (int q = 0; q < 4; q++) for (int s = 0; s < 2; s++)
        if (N[q][s] >= 0 && M[q][s] == 1) isent[N[q][s]] = 1;
    for (int L = L0; L <= L1; L++) {
        int best = -1000; unsigned long bw = 0; int bx = 0; long maxs = 0, nleave = 0, nlong = 0, nw = 0;
        unsigned long mask = (L >= 3) ? ((1UL << (L - 2)) - 1) : 0;
        for (unsigned long w = 1UL << (L - 1); w < (1UL << L); w++) {
            if (no000 && L >= 3) { unsigned long z = ~w; if ((z & (z >> 1) & (z >> 2)) & mask) continue; }
            nw++;
            for (int X = 0; X < 4; X++) {
                if (!isent[X]) continue;
                long st = 0; int kind; int d = run(w, L, X, &st, &kind);
                if (kind == 2) { nleave++; continue; }
                if (kind == 3) { nlong++; continue; }
                if (st > maxs) maxs = st;
                if (d > best) { best = d; bw = w; bx = X; }
            }
        }
        printf("L=%d words %ld depth %d (word ", L, nw, best);
        for (int i = 0; i < L; i++) putchar('0' + ((bw >> i) & 1));
        printf(" entry %c) max steps %ld leave %ld long %ld\n", "ABCD"[bx], maxs, nleave, nlong);
        fflush(stdout);
    }
}
