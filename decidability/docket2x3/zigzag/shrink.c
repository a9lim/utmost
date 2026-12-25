/* shrink.c: smaller side automata for the frontier count of
 * `---2LB1RB_1LB2RB0RA` (see frontier.c).
 *
 *   cc -O2 -o shrink shrink.c && ./shrink left.txt right.txt out-left.txt out-right.txt [TRIES]
 *
 * Reads two side automata (tables in the syntax of `docket --lprod`: states
 * separated by `/`, successors on 0,1,2 by commas, state 0 for the blank
 * half-tape).  A right state other than 0 that every symbol sends to itself
 * is taken for the class of right half-tapes with a 0 inside and left alone.
 *
 * g(class) is the largest number of frontier classes on a path of class
 * transitions.  The program merges states greedily, two at a time, closing
 * under the transition tables, and keeps a merge when g stays finite.  It
 * tries the pairs whose rows of g differ in the fewest places first.  What
 * it writes is checked again from scratch before it is written, and the
 * values of g go to out-left.txt.g (one line per left state, a digit in
 * base 36 for each (q, s, right state)).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define CAP 30
static const int T[2][3][3] = {
    {{-1, 0, 0}, {2, 0, 1}, {1, 1, 1}},
    {{1, 0, 1}, {2, 1, 1}, {0, 1, 0}}};

typedef struct { int k; int (*d)[3]; int *ps, *pl; } Aut; /* preds of (state,x): pl[ps[s*3+x] .. ps[s*3+x+1]) */

static Aut read_aut(const char *path) {
    FILE *f = fopen(path, "r"); if (!f) { perror(path); exit(1); }
    fseek(f, 0, SEEK_END); long n = ftell(f); rewind(f);
    char *buf = malloc(n + 1); n = fread(buf, 1, n, f); buf[n] = 0; fclose(f);
    Aut A; A.k = 1; for (char *p = buf; *p; p++) if (*p == '/') A.k++;
    A.d = malloc(A.k * sizeof *A.d);
    char *p = buf;
    for (int s = 0; s < A.k; s++) for (int x = 0; x < 3; x++) { A.d[s][x] = (int)strtol(p, &p, 10); p++; }
    free(buf); A.ps = A.pl = NULL; return A;
}
static void preds(Aut *A) {
    free(A->ps); free(A->pl);
    A->ps = calloc(A->k * 3 + 1, sizeof(int)); A->pl = malloc(A->k * 3 * sizeof(int));
    for (int s = 0; s < A->k; s++) for (int x = 0; x < 3; x++) A->ps[A->d[s][x] * 3 + x + 1]++;
    for (int i = 0; i < A->k * 3; i++) A->ps[i + 1] += A->ps[i];
    int *fill = malloc(A->k * 3 * sizeof(int)); memcpy(fill, A->ps, A->k * 3 * sizeof(int));
    for (int s = 0; s < A->k; s++) for (int x = 0; x < 3; x++) A->pl[fill[A->d[s][x] * 3 + x]++] = s;
    free(fill);
}
static int junk_state(const Aut *R) {
    for (int b = 1; b < R->k; b++) if (R->d[b][0] == b && R->d[b][1] == b && R->d[b][2] == b) return b;
    return -1;
}
static inline int terminal(int a, int q, int s, int b, int z) {
    return b == z || T[q][s][0] < 0 || (a == 0 && ((q == 0 && s == 1) || (q == 1 && s == 0)));
}
static inline int frontier(int a, int q, int s, int b) { return q == 1 && s == 0 && b == 0 && a != 0; }

/* the least g; returns its largest value, or -1 when a frontier class lies on a cycle */
static uint8_t *G, *queued; static uint32_t *stack; static long cap_nodes;
static int potential(const Aut *L, const Aut *R, int z) {
    int kl = L->k, kr = R->k; long N = (long)kl * 6 * kr;
    if (N > cap_nodes) { cap_nodes = N; G = realloc(G, N); queued = realloc(queued, N); stack = realloc(stack, N * sizeof *stack); }
    memset(G, 0, N); memset(queued, 0, N);
    long top = 0;
    for (int a = 1; a < kl; a++) { long c = (((long)a * 2 + 1) * 3 + 0) * kr; G[c] = 1; queued[c] = 1; stack[top++] = (uint32_t)c; }
    while (top) {
        long c = stack[--top]; queued[c] = 0; int v = G[c];
        int b1 = (int)(c % kr); long r = c / kr; int x = (int)(r % 3); r /= 3; int q1 = (int)(r % 2); int a1 = (int)(r / 2);
        for (int q = 0; q < 2; q++) for (int s = 0; s < 3; s++) {
            if (T[q][s][0] < 0 || T[q][s][2] != q1) continue;
            int w = T[q][s][0];
            if (T[q][s][1] == 1) {
                int b = R->d[b1][x]; if (b == z) continue;
                for (int i = L->ps[a1 * 3 + w]; i < L->ps[a1 * 3 + w + 1]; i++) {
                    int a = L->pl[i]; if (terminal(a, q, s, b, z)) continue;
                    long p = (((long)a * 2 + q) * 3 + s) * kr + b; int nv = v + frontier(a, q, s, b);
                    if (nv > G[p]) { if (nv > CAP) return -1; G[p] = (uint8_t)nv; if (!queued[p]) { queued[p] = 1; stack[top++] = (uint32_t)p; } }
                }
            } else {
                int a = L->d[a1][x];
                for (int i = R->ps[b1 * 3 + w]; i < R->ps[b1 * 3 + w + 1]; i++) {
                    int b = R->pl[i]; if (terminal(a, q, s, b, z)) continue;
                    long p = (((long)a * 2 + q) * 3 + s) * kr + b; int nv = v + frontier(a, q, s, b);
                    if (nv > G[p]) { if (nv > CAP) return -1; G[p] = (uint8_t)nv; if (!queued[p]) { queued[p] = 1; stack[top++] = (uint32_t)p; } }
                }
            }
        }
    }
    int gmax = 0; for (long c = 0; c < N; c++) if (G[c] > gmax) gmax = G[c];
    return gmax;
}

static int *uf;
static int find(int s) { while (uf[s] != s) { uf[s] = uf[uf[s]]; s = uf[s]; } return s; }
/* merge i and j, close under the table; fails when a kept state would merge. Returns the quotient. */
static int merged(const Aut *A, int i, int j, int keep, Aut *Q) {
    int k = A->k; uf = realloc(uf, k * sizeof *uf);
    for (int s = 0; s < k; s++) uf[s] = s;
    uf[find(i)] = find(j);
    for (int changed = 1; changed;) {
        changed = 0;
        for (int s = 0; s < k; s++) { int r = find(s); if (r == s) continue;
            for (int x = 0; x < 3; x++) { int u = find(A->d[s][x]), v = find(A->d[r][x]); if (u != v) { uf[u] = v; changed = 1; } } }
    }
    int *id = malloc(k * sizeof *id), n = 0;
    for (int s = 0; s < k; s++) id[s] = -1;
    for (int s = 0; s < k; s++) { int r = find(s); if (id[r] < 0) id[r] = n++; id[s] = id[r]; }
    /* state 0 and the junk state stay alone */
    for (int s = 1; s < k; s++) if (id[s] == id[0] || (keep >= 0 && s != keep && id[s] == id[keep])) { free(id); return 0; }
    Q->k = n; Q->d = malloc(n * sizeof *Q->d); Q->ps = Q->pl = NULL;
    for (int s = 0; s < k; s++) for (int x = 0; x < 3; x++) Q->d[id[s]][x] = id[A->d[s][x]];
    free(id); preds(Q); return 1;
}
static void drop(Aut *A) { free(A->d); free(A->ps); free(A->pl); }
static void write_aut(const char *path, const Aut *A) {
    FILE *f = fopen(path, "w");
    for (int s = 0; s < A->k; s++) fprintf(f, "%s%d,%d,%d", s ? "/" : "", A->d[s][0], A->d[s][1], A->d[s][2]);
    fprintf(f, "\n"); fclose(f);
}
typedef struct { int d, i, j; } Cand;
static int cmpc(const void *a, const void *b) { return ((const Cand *)a)->d - ((const Cand *)b)->d; }

/* one accepted merge on the given side, or 0 */
static int step(Aut *L, Aut *R, int side, int tries) {
    int z = junk_state(R);
    if (potential(L, R, z) < 0) { fprintf(stderr, "input has a cycle\n"); exit(1); }
    Aut *A = side ? R : L; int k = A->k, kl = L->k, kr = R->k;
    int width = side ? kl * 6 : 6 * kr;
    uint8_t *rows = malloc((long)k * width);
    for (int a = 0; a < kl; a++) for (int qs = 0; qs < 6; qs++) for (int b = 0; b < kr; b++) {
        uint8_t v = G[((long)a * 6 + qs) * kr + b];
        if (side) rows[(long)b * width + a * 6 + qs] = v; else rows[(long)a * width + qs * kr + b] = v;
    }
    int keep = side ? z : -1;
    long nc = 0; Cand *cs = malloc((long)k * k / 2 * sizeof *cs + sizeof *cs);
    for (int i = 1; i < k; i++) { if (i == keep) continue;
        for (int j = i + 1; j < k; j++) { if (j == keep) continue;
            int d = 0; const uint8_t *ri = rows + (long)i * width, *rj = rows + (long)j * width;
            for (int t = 0; t < width; t++) d += ri[t] != rj[t];
            cs[nc].d = d; cs[nc].i = i; cs[nc].j = j; nc++; } }
    qsort(cs, nc, sizeof *cs, cmpc); free(rows);
    int done = 0;
    for (long c = 0; c < nc && c < tries && !done; c++) {
        Aut Q;
        if (!merged(A, cs[c].i, cs[c].j, keep, &Q)) continue;
        int ok = side ? potential(L, &Q, junk_state(&Q)) : potential(&Q, R, z);
        if (ok >= 0) { drop(A); *A = Q; done = 1; } else drop(&Q);
    }
    free(cs); return done;
}

int main(int argc, char **argv) {
    Aut L = read_aut(argv[1]), R = read_aut(argv[2]); preds(&L); preds(&R);
    int tries = argc > 5 ? atoi(argv[5]) : 200;
    int g0 = potential(&L, &R, junk_state(&R));
    fprintf(stderr, "start: %d x %d, largest g %d\n", L.k, R.k, g0);
    for (int moved = 1, round = 0; moved; round++) {
        moved = 0;
        while (step(&L, &R, 0, tries)) moved = 1;
        while (step(&L, &R, 1, tries)) moved = 1;
        fprintf(stderr, "round %d: %d x %d\n", round, L.k, R.k);
    }
    int g1 = potential(&L, &R, junk_state(&R));
    if (g1 < 0) { fprintf(stderr, "result has a cycle\n"); return 1; }
    printf("%d left states, %d right states, largest g %d\n", L.k, R.k, g1);
    write_aut(argv[3], &L); write_aut(argv[4], &R);
    char path[1024]; snprintf(path, sizeof path, "%s.g", argv[3]);
    FILE *f = fopen(path, "w");
    for (int a = 0; a < L.k; a++) { for (long i = 0; i < 6L * R.k; i++) fputc("0123456789abcdefghijklmnopqrstuvwxyz"[G[(long)a * 6 * R.k + i]], f); fputc('\n', f); }
    fclose(f);
    return 0;
}
