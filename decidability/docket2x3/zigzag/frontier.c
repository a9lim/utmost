/* frontier.c: how often can a run of `---2LB1RB_1LB2RB0RA` come back to the
 * frontier, counted over classes of configurations.
 *
 *   cc -O2 -o frontier frontier.c && ./frontier J JR [left.txt right.txt]
 *
 * A frontier configuration is B on a blank with a blank right half-tape and
 * a left half-tape that is not blank.  The machine writes only 1 and 2 when
 * it moves left, so in a run from a frontier configuration the right
 * half-tape is a word over {1,2}.
 *
 * Classes: the left half-tape by its last J cells (and whether it is blank),
 * the right half-tape by its whole content when that is a word over {1,2} of
 * length <= JR, and by its JR cells at the far end and its nearest cell when
 * it is longer.  Right half-tapes with a 0 inside are one class that the
 * count ignores.
 *
 * g(class) = the largest number of frontier classes on a path of class
 * transitions from it.  When that is finite for every class, g is a function
 * of the class that never rises along a step and falls at every step from a
 * frontier configuration.  The program prints the distribution of g and the
 * smallest pair of side automata on which g is still a function of the
 * class (tables in the syntax of `docket --lprod/--rprod`).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define CAP 60
static int J, JR, KL, KR, ZR;
static long P3J;
/* machine: A=0, B=1 */
static const int T[2][3][3] = {
    /* A */ {{-1, 0, 0}, {2, 0, 1}, {1, 1, 1}},   /* write, dir (0=L,1=R), next */
    /* B */ {{1, 0, 1}, {2, 1, 1}, {0, 1, 0}}};

static inline int dL(int a, int x) {
    if (a == 0) return x == 0 ? 0 : 1 + x;
    return 1 + (int)(((long)(a - 1) * 3 + x) % P3J);
}
static int invL(int a, int x, int *out) { /* a' with dL(a',x)=a */
    int k = 0;
    if (a == 0) { if (x == 0) out[k++] = 0; return k; }
    int win = a - 1;
    if (win % 3 != x) return 0;
    for (int c = 0; c < 3; c++) out[k++] = 1 + (int)(c * (P3J / 3) + win / 3);
    if (x != 0 && win == x) out[k++] = 0;
    return k;
}
static inline int rlen(int b) { int L = 0; while ((2 << L) - 1 <= b) L++; return L; }
static inline int dR(int b, int x) {
    if (b == ZR) return ZR;
    if (x == 0) return b == 0 ? 0 : ZR;
    int longbase = (2 << JR) - 1;
    if (b >= longbase) { int F = (b - longbase) >> 1; return longbase + F * 2 + (x - 1); }
    int L = rlen(b), bits = b - ((1 << L) - 1);
    if (L < JR) return (2 << L) - 1 + bits * 2 + (x - 1);
    return longbase + bits * 2 + (x - 1);
}
static int invR(int b, int x, int *out) { /* b' != junk with dR(b',x)=b */
    int k = 0, longbase = (2 << JR) - 1;
    if (b == ZR) return 0;
    if (b == 0) { if (x == 0) out[k++] = 0; return k; }
    if (x == 0) return 0;
    if (b >= longbase) {
        int F = (b - longbase) >> 1, W = ((b - longbase) & 1) + 1;
        if (W != x) return 0;
        out[k++] = (1 << JR) - 1 + F; out[k++] = longbase + F * 2; out[k++] = longbase + F * 2 + 1;
        return k;
    }
    int L = rlen(b), bits = b - ((1 << L) - 1);
    if ((bits & 1) + 1 != x) return 0;
    out[k++] = (1 << (L - 1)) - 1 + (bits >> 1);
    return k;
}
static inline long node(int a, int q, int s, int b) { return (((long)a * 2 + q) * 3 + s) * KR + b; }
static inline int terminal(int a, int q, int s, int b) {
    if (b == ZR) return 1;
    if (T[q][s][0] < 0) return 1;
    if (a == 0 && ((q == 0 && s == 1) || (q == 1 && s == 0))) return 1;
    return 0;
}
static inline int frontier(int a, int q, int s, int b) { return q == 1 && s == 0 && b == 0 && a != 0; }

static uint64_t mix(uint64_t h, uint64_t v) { h ^= v + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2); return h * 0xff51afd7ed558ccdULL; }
static int cmp64(const void *a, const void *b) { uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b; return x < y ? -1 : x > y; }
/* classes of 0..n-1 by key, numbered by first appearance */
static int number(int n, uint64_t *key, int *cls) {
    uint64_t *s = malloc(n * sizeof *s); memcpy(s, key, n * sizeof *s); qsort(s, n, sizeof *s, cmp64);
    int m = 0; for (int i = 0; i < n; i++) if (i == 0 || s[i] != s[i - 1]) s[m++] = s[i];
    int *id = malloc(m * sizeof *id); for (int i = 0; i < m; i++) id[i] = -1;
    int next = 0;
    for (int i = 0; i < n; i++) {
        uint64_t *p = bsearch(&key[i], s, m, sizeof *s, cmp64);
        if (id[p - s] < 0) id[p - s] = next++;
        cls[i] = id[p - s];
    }
    free(s); free(id); return next;
}
static int moore(int n, uint64_t *key, int (*d)(int, int), int *cls) {
    int k = number(n, key, cls), k2;
    for (;;) {
        for (int i = 0; i < n; i++) {
            uint64_t h = mix(1, cls[i]);
            for (int x = 0; x < 3; x++) h = mix(h, cls[d(i, x)]);
            key[i] = h;
        }
        k2 = number(n, key, cls);
        if (k2 == k) return k;
        k = k2;
    }
}
static void table(const char *path, int n, int k, int *cls, int (*d)(int, int)) {
    int *rep = malloc(k * sizeof *rep); for (int i = 0; i < k; i++) rep[i] = -1;
    for (int i = 0; i < n; i++) if (rep[cls[i]] < 0) rep[cls[i]] = i;
    FILE *f = fopen(path, "w");
    for (int c = 0; c < k; c++)
        fprintf(f, "%s%d,%d,%d", c ? "/" : "", cls[d(rep[c], 0)], cls[d(rep[c], 1)], cls[d(rep[c], 2)]);
    fprintf(f, "\n"); fclose(f); free(rep);
}

int main(int argc, char **argv) {
    J = atoi(argv[1]); JR = atoi(argv[2]);
    P3J = 1; for (int i = 0; i < J; i++) P3J *= 3;
    KL = 1 + (int)P3J; KR = 4 << JR; ZR = KR - 1;
    long N = (long)KL * 6 * KR;
    fprintf(stderr, "left states %d, right states %d, classes %ld\n", KL, KR, N);
    uint8_t *g = calloc(N, 1), *queued = calloc(N, 1);
    uint32_t *stack = malloc(N * sizeof *stack); long top = 0;
    for (int a = 1; a < KL; a++) { long c = node(a, 1, 0, 0); g[c] = 1; queued[c] = 1; stack[top++] = (uint32_t)c; }
    int la[4], lb[4];
    while (top) {
        long c = stack[--top]; queued[c] = 0;
        int v = g[c];
        int b1 = (int)(c % KR); long r = c / KR; int x = (int)(r % 3); r /= 3; int q1 = (int)(r % 2); int a1 = (int)(r / 2);
        for (int q = 0; q < 2; q++) for (int s = 0; s < 3; s++) {
            if (T[q][s][0] < 0 || T[q][s][2] != q1) continue;
            int w = T[q][s][0];
            if (T[q][s][1] == 1) {
                int b = dR(b1, x); if (b == ZR) continue;
                int n = invL(a1, w, la);
                for (int i = 0; i < n; i++) {
                    if (terminal(la[i], q, s, b)) continue;
                    long p = node(la[i], q, s, b); int nv = v + frontier(la[i], q, s, b);
                    if (nv > g[p]) { if (nv > CAP) { printf("a frontier class lies on a cycle\n"); return 1; }
                        g[p] = (uint8_t)nv; if (!queued[p]) { queued[p] = 1; stack[top++] = (uint32_t)p; } }
                }
            } else {
                int a = dL(a1, x);
                int n = invR(b1, w, lb);
                for (int i = 0; i < n; i++) {
                    if (terminal(a, q, s, lb[i])) continue;
                    long p = node(a, q, s, lb[i]); int nv = v + frontier(a, q, s, lb[i]);
                    if (nv > g[p]) { if (nv > CAP) { printf("a frontier class lies on a cycle\n"); return 1; }
                        g[p] = (uint8_t)nv; if (!queued[p]) { queued[p] = 1; stack[top++] = (uint32_t)p; } }
                }
            }
        }
    }
    long hist[CAP + 1] = {0}; int gmax = 0;
    for (long c = 0; c < N; c++) { hist[g[c]]++; if (g[c] > gmax) gmax = g[c]; }
    printf("largest g %d; classes by g:", gmax);
    for (int v = 0; v <= gmax; v++) printf(" %ld", hist[v]);
    printf("\n");
    /* junk right half-tapes sit above everything */
    for (int a = 0; a < KL; a++) for (int qs = 0; qs < 6; qs++) g[node(a, qs / 3, qs % 3, ZR)] = (uint8_t)(gmax + 1);
    uint64_t *key = malloc((KL > KR ? KL : KR) * sizeof *key);
    int *cl = malloc(KL * sizeof *cl), *cr = malloc(KR * sizeof *cr);
    for (int a = 0; a < KL; a++) { uint64_t h = a == 0 ? 7 : 3; long base = node(a, 0, 0, 0); for (long i = 0; i < 6L * KR; i++) h = mix(h, g[base + i]); key[a] = h; }
    int kl = moore(KL, key, dL, cl);
    for (int b = 0; b < KR; b++) { uint64_t h = b == 0 ? 7 : 3; for (int a = 0; a < KL; a++) for (int qs = 0; qs < 6; qs++) h = mix(h, g[node(a, qs / 3, qs % 3, b)]); key[b] = h; }
    int kr = moore(KR, key, dR, cr);
    printf("smallest automata that keep g: %d left states, %d right states\n", kl, kr);
    if (argc > 4) { table(argv[3], KL, kl, cl, dL); table(argv[4], KR, kr, cr, dR); }
    return 0;
}
