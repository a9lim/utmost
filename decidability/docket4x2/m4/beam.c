/* beam search for large growth of A visits: words built by prepending tokens 0, 11, 10 (near end),
   starting from short far ends; keep the B best by (growth, random tiebreak) at each length.
   usage: beam B MAXLEN SEED */
#include <stdio.h>
#include <stdlib.h>
#include "vis.h"
static char t[MAXT];
typedef struct { char w[512]; int n; int g; unsigned key; } W;
static int cmpw(const void *a, const void *b) {
    const W *x = a, *y = b;
    if (x->g != y->g) return y->g - x->g;
    return (x->key > y->key) - (x->key < y->key);
}
int main(int argc, char **argv) {
    int B = atoi(argv[1]), MAXL = atoi(argv[2]); srand(atoi(argv[3]));
    W *cur = calloc(4 * B + 64, sizeof(W)), *nxt = calloc(4 * B + 64, sizeof(W));
    int nc = 0;
    /* seeds: every word of 1..8 cells ending in 1 */
    for (int n = 1; n <= 8; n++) for (int x = 0; x < (1 << (n - 1)); x++) {
        W s; s.n = n; for (int i = 0; i < n - 1; i++) s.w[i] = (x >> i) & 1; s.w[n-1] = 1;
        int L; long st; int r = visit(s.w, n, t, &L, &st, 10000000L);
        if (r < 1) continue;
        s.g = L - n; s.key = rand(); if (nc < 4 * B) cur[nc++] = s;
    }
    int best = -1;
    for (int len = 0; len < MAXL; len++) {
        int nn = 0;
        for (int i = 0; i < nc; i++) {
            static const char *tok[] = {"0", "11", "10"};
            for (int k = 0; k < 3; k++) {
                int tl = k == 0 ? 1 : 2;
                if (cur[i].n + tl > 500) continue;
                W s; s.n = cur[i].n + tl;
                for (int j = 0; j < tl; j++) s.w[j] = tok[k][j] - '0';
                memcpy(s.w + tl, cur[i].w, cur[i].n);
                int L; long st; int r = visit(s.w, s.n, t, &L, &st, 100000000L);
                if (r < 1) continue;
                s.g = L - s.n; s.key = rand();
                if (s.g > best) { best = s.g; printf("g=%d n=%d steps=%ld ", s.g, s.n, st); for (int j = 0; j < s.n; j++) putchar('0' + s.w[j]); putchar('\n'); fflush(stdout); }
                nxt[nn++] = s;
                if (nn >= 4 * B) goto done;
            }
        }
        done:
        qsort(nxt, nn, sizeof(W), cmpw);
        nc = nn < B ? nn : B;
        W *tmp = cur; cur = nxt; nxt = tmp;
        if (len % 10 == 0) { fprintf(stderr, "len %d beam %d top g %d\n", len, nc, cur[0].g); }
    }
    return 0;
}
