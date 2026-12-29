/* dbl.c: the slow-glider question of dbg.c without a global visited set.
 *
 * Same diagram as dbg.c (nodes = 2p cells of row 0, an edge per valid
 * window of 2p + 1 cells).  Starting from the non-ether successors of the
 * ether cycle, expand layer by layer, deduplicating each layer (sort) but
 * not against earlier layers, and never continuing from an ether node.
 *
 *  - If some node of a layer has an ether successor, the row
 *    ether ... node ether is a localized structure of period (p, d) (HIT).
 *  - If the layers run out (an empty layer) with no hit, the part of the
 *    diagram reachable from ether through non-ether nodes is finite and
 *    acyclic and never returns to ether: no localized structure of period
 *    (p, d) exists in ether at any width.  This is the same statement as
 *    dbg.c's B = ether, proved with memory for three layers rather than all
 *    of F.  (A node reached at several depths is expanded once per depth,
 *    so the work is the sum of the layer sizes.)
 *  - If the depth passes --maxdepth, the reachable non-ether part has a
 *    cycle or is very deep; nothing is claimed (rerun dbg.c with --comp).
 *
 *   dbl p d [--maxdepth M] [--threads T] [--zero-dead]
 *
 * --zero-dead treats the all-zero node as dead (the ether-to-zeros wall is
 * a path into a self-loop that never returns, so it would otherwise loop).
 *
 * Build: clang -O3 -march=native -o dbl dbl.c        (p <= 31)
 *        clang -O3 -march=native -DWIDE -o dblw dbl.c (p <= 63)
 */
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#ifdef WIDE
typedef unsigned __int128 K;
#define MAXP 63
#else
typedef uint64_t K;
#define MAXP 31
#endif

static int P, D, N;
static K MASK;
static K eth[14];
static int neth;
static int zero_dead = 0;

static inline int fp_ok(K w) {
    K x = w;
    for (int k = 0; k < P; k++) {
        K b = x >> 1, c = x >> 2;
        x = (b | c) & ~(x & b & c);
    }
    return (int)(x & 1) == (int)((w >> (P - D)) & 1);
}

static inline int is_eth(K k) {
    for (int i = 0; i < neth; i++) if (eth[i] == k) return 1;
    return 0;
}

static double now(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}

static int cmpk(const void *a, const void *b) {
    K x = *(const K *)a, y = *(const K *)b;
    return x < y ? -1 : x > y;
}

/* radix sort for speed on big layers (keys up to 128 bits, 2p used) */
static void sortk(K *a, uint64_t n, K *tmp) {
    if (n < 4096) { qsort(a, n, sizeof(K), cmpk); return; }
    int bits = N;
    K *src = a, *dst = tmp;
    uint64_t cnt[1 << 16];
    for (int sh = 0; sh < bits; sh += 16) {
        memset(cnt, 0, sizeof(cnt));
        for (uint64_t i = 0; i < n; i++) cnt[(uint64_t)(src[i] >> sh) & 0xffff]++;
        uint64_t s = 0;
        for (int b = 0; b < (1 << 16); b++) { uint64_t c = cnt[b]; cnt[b] = s; s += c; }
        for (uint64_t i = 0; i < n; i++) dst[cnt[(uint64_t)(src[i] >> sh) & 0xffff]++] = src[i];
        K *t = src; src = dst; dst = t;
    }
    if (src != a) memcpy(a, src, n * sizeof(K));
}

typedef struct {
    K *in; uint64_t lo, hi;
    K *out; uint64_t nout;
    int hit; K hitnode;
} Job;

static void *work(void *arg) {
    Job *j = arg;
    uint64_t m = 0;
    for (uint64_t i = j->lo; i < j->hi; i++) {
        K u = j->in[i];
        for (int b = 0; b < 2; b++) {
            K w = u | ((K)b << N);
            if (!fp_ok(w)) continue;
            K v = w >> 1;
            if (is_eth(v)) { if (!j->hit) { j->hit = 1; j->hitnode = u; } continue; }
            if (zero_dead && v == 0) continue;
            j->out[m++] = v;
        }
    }
    j->nout = m;
    return NULL;
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: dbl p d [--maxdepth M] [--threads T] [--zero-dead]\n"); return 1; }
    P = atoi(argv[1]); D = atoi(argv[2]);
    if (P < 1 || P > MAXP) { fprintf(stderr, "p out of range for this build\n"); return 1; }
    N = 2 * P;
    MASK = (N >= (int)(8 * sizeof(K))) ? ~(K)0 : (((K)1 << N) - 1);
    int maxdepth = 2000, T = 1;
    for (int i = 3; i < argc; i++) {
        if (!strcmp(argv[i], "--maxdepth")) maxdepth = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--threads")) T = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--zero-dead")) zero_dead = 1;
    }
    if ((D + 4 * P) % 14) { printf("RESULT (%d,%d) not an ether period\n", P, D); return 0; }
    const char *ES = "00010011011111";
    neth = 0;
    for (int x0 = 0; x0 < 14; x0++) {
        K k = 0;
        for (int j = 0; j < N; j++) if (ES[(x0 + j) % 14] == '1') k |= (K)1 << j;
        int dup = 0;
        for (int i = 0; i < neth; i++) if (eth[i] == k) dup = 1;
        if (!dup) eth[neth++] = k;
        K w = k | ((K)(ES[(x0 + N) % 14] == '1') << N);
        if (!fp_ok(w)) { printf("ether not invariant (bug)\n"); return 3; }
    }
    double t0 = now();
    /* layer 1: non-ether successors of ether */
    uint64_t cap = 1 << 20;
    K *cur = malloc(sizeof(K) * cap);
    uint64_t n = 0;
    for (int i = 0; i < neth; i++)
        for (int b = 0; b < 2; b++) {
            K w = eth[i] | ((K)b << N);
            if (fp_ok(w) && !is_eth(w >> 1) && !(zero_dead && (w >> 1) == 0)) cur[n++] = w >> 1;
        }
    qsort(cur, n, sizeof(K), cmpk);
    uint64_t m = 0;
    for (uint64_t i = 0; i < n; i++) if (!m || cur[i] != cur[m - 1]) cur[m++] = cur[i];
    n = m;
    uint64_t total = n, maxl = n, rawtotal = n;
    int depth = 1;
    int hit = 0;
    K hitnode = 0;
    while (n) {
        if (depth > maxdepth) {
            printf("RESULT (%d,%d) depth passed %d with %llu nodes in the layer: undecided "
                   "(a cycle off ether, or very deep)\n", P, D, maxdepth, (unsigned long long)n);
            return 0;
        }
        /* expand in T chunks */
        K *nxt = malloc(sizeof(K) * (2 * n + 16));
        if (!nxt) { printf("RESULT alloc failed at depth %d, layer %llu\n", depth, (unsigned long long)n); return 2; }
        Job jobs[64];
        pthread_t th[64];
        if (T > 64) T = 64;
        uint64_t per = (n + T - 1) / T, off = 0;
        K *outs = nxt;
        for (int t = 0; t < T; t++) {
            jobs[t].in = cur; jobs[t].lo = t * per < n ? t * per : n;
            jobs[t].hi = (t + 1) * per < n ? (t + 1) * per : n;
            jobs[t].out = outs + 2 * jobs[t].lo; jobs[t].hit = 0;
            pthread_create(&th[t], NULL, work, &jobs[t]);
        }
        uint64_t nn = 0;
        for (int t = 0; t < T; t++) {
            pthread_join(th[t], NULL);
            if (jobs[t].hit && !hit) { hit = 1; hitnode = jobs[t].hitnode; }
            memmove(nxt + nn, jobs[t].out, jobs[t].nout * sizeof(K));
            nn += jobs[t].nout;
        }
        (void)off;
        if (hit) {
            printf("RESULT (%d,%d) HIT at depth %d: a non-ether node with an ether successor; node cells ",
                   P, D, depth);
            for (int j = 0; j < N; j++) putchar('0' + (int)((hitnode >> j) & 1));
            printf("\n");
            return 0;
        }
        rawtotal += nn;
        free(cur);
        K *tmp = malloc(sizeof(K) * (nn + 16));
        sortk(nxt, nn, tmp);
        free(tmp);
        m = 0;
        for (uint64_t i = 0; i < nn; i++) if (!m || nxt[i] != nxt[m - 1]) nxt[m++] = nxt[i];
        cur = realloc(nxt, sizeof(K) * (m + 16));
        n = m;
        depth++;
        total += n;
        if (n > maxl) maxl = n;
        fprintf(stderr, "  depth %d: layer %llu (total %llu, %.1f s)\n", depth, (unsigned long long)n,
                (unsigned long long)total, now() - t0);
    }
    printf("RESULT (%d,%d) no localized structure: layers ran out at depth %d; "
           "sum of layers %llu, largest %llu, paths before dedupe %llu (%.1f s)\n", P, D, depth - 1,
           (unsigned long long)total, (unsigned long long)maxl, (unsigned long long)rawtotal, now() - t0);
    return 0;
}
