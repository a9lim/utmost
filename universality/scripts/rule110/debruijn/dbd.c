/* dbd.c: the search of dbg.c / dbl.c by depth-first search, in memory
 * proportional to the depth, on many threads.
 *
 * Same diagram as dbg.c: a node is 2p cells of row 0 (bit j = cell j, left
 * to right), an edge u -> v per window w of 2p + 1 cells, u = w mod 2^2p,
 * v = w >> 1, present iff f^p(w) = w[p - d].
 *
 * From the source cycle (SRC, a periodic word or "ether") walk rightward
 * (leftward from TGT with --back) through every path that avoids the
 * source cycle's nodes:
 *  - a step onto a node of the target cycle is a HIT: the row SRC ... TGT
 *    exists (for SRC = TGT = ether, a localized structure of period
 *    (p, d) at any width; for SRC = a B stream and TGT = an A stream, a
 *    stationary gun between them);
 *  - if every path ends (no successor off the source cycle) with no hit,
 *    the part of the diagram reachable from the source off its cycle is
 *    finite and acyclic and never meets the target: no such row exists,
 *    and SRC on the left continues only as SRC (for --back: TGT on the
 *    right is preceded only by TGT).  This is dbg.c's statement; it needs
 *    no visited set because the walk is a tree search, whose size is the
 *    number of paths.  In Rule 110's diagrams that has been the number of
 *    nodes or within 0.1% of it (a node has one predecessor in the
 *    reachable part, almost always), which `paths` versus dbg.c's F checks;
 *  - a path longer than --maxdepth means a cycle off the source (or a very
 *    deep tree): UNDECIDED, and the path's last nodes are printed.
 *
 *   dbd p d SRC TGT [--back] [--threads T] [--maxdepth M] [--zero-dead]
 *                   [--split K]
 *
 * --returns-ok: a step onto the target ends that path quietly (counted)
 * instead of being a hit.  With SRC = TGT = ether at d = 0 this asks
 * whether anything but ether's own excursions (C gliders, all returning)
 * and the wall (with --zero-dead) lies right of ether: a NONE then means no
 * stationary gun of that period has ether on its left, whatever it emits.
 *
 * --deep D1 (default off) --deepdfs D (256) --deepcap LOG2 (28):
 * past D1 below a prefix root the search keeps a visited set (see "deep
 * region" below), so cycles off the source end in UNREACHABLE (target not
 * reachable; the reachable part may hold cycles) rather than UNDECIDED.
 * NONE still means every path ends: the deep region was never entered.
 *
 * --estimate W: Knuth's estimate of the tree size from W random walks.
 * --roots A B: only prefix roots A .. B - 1 (to look at a slow part).
 * --via ROW: only the prefix roots that are windows of ROW (a control that
 *   the search finds a known row in a diagram too big to search whole).
 * --plain: the original worker (no light-cone reuse, no deep region).
 *
 * --zero-dead: the all-zero node is a dead end (at d = 0 ether's right
 * edge on zeros, the period-7 wall, is a path into the zero self-loop).
 *
 * Build: clang -O3 -march=native -o dbd dbd.c              (p <= 31)
 *        clang -O3 -march=native -DMID -o dbdm dbd.c       (p <= 32)
 *        clang -O3 -march=native -DWIDE -o dbdw dbd.c      (p <= 63)
 */
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <math.h>

#if defined(WIDE)
typedef unsigned __int128 K;
typedef unsigned __int128 W;
#define MAXP 63
#elif defined(MID)
typedef uint64_t K;
typedef unsigned __int128 W;
#define MAXP 32
#else
typedef uint64_t K;
typedef uint64_t W;
#define MAXP 31
#endif

static int P, D, N;
static K MASK;
static int dirrev = 0, zero_dead = 0, maxdepth = 2000, returns_ok = 0;
static _Atomic uint64_t returns;

static inline int fp_ok(W w) {
    W x = w;
    for (int k = 0; k < P; k++) {
        W b = x >> 1, c = x >> 2;
        x = (b | c) & ~(x & b & c);
    }
    return (int)(x & 1) == (int)((w >> (P - D)) & 1);
}

/* successors in the walk's direction */
static inline int nexts(K u, K o[2]) {
    int n = 0;
    for (int b = 0; b < 2; b++) {
        if (!dirrev) {
            W w = (W)u | ((W)b << N);
            if (fp_ok(w)) o[n++] = (K)(w >> 1);
        } else {
            W w = ((W)u << 1) | (W)b;
            if (fp_ok(w)) o[n++] = (K)w & MASK;
        }
    }
    return n;
}

/* a small set of nodes (the source and target cycles): a list plus an
   open-addressing table of 2^14 slots, so lookups stay O(1) with a few
   thousand nodes (several long backgrounds in SRC) */
#define SETCAP 8192
#define SETSLOTS 16384
typedef struct { int n; K st[SETCAP]; K tab[SETSLOTS]; uint8_t used[SETSLOTS]; } Set;
static Set srcset, tgtset;
static inline unsigned fkey(K k) {
    uint64_t z = (uint64_t)k ^ ((uint64_t)(k >> 32 >> 32) * 0xbf58476d1ce4e5b9ULL);
    z ^= z >> 29; z *= 0x9e3779b97f4a7c15ULL;
    return (unsigned)(z >> 50);   /* 14 bits */
}
static inline int inset(const Set *s, K k) {
    unsigned i = fkey(k);
    while (s->used[i]) { if (s->tab[i] == k) return 1; i = (i + 1) & (SETSLOTS - 1); }
    return 0;
}
static void set_put(Set *s, K k) {
    unsigned i = fkey(k);
    while (s->used[i]) { if (s->tab[i] == k) return; i = (i + 1) & (SETSLOTS - 1); }
    s->used[i] = 1; s->tab[i] = k;
    s->st[s->n++] = k;
}

static void set_add_word(Set *s, const char *word) {
    if (!strcmp(word, "ether")) word = "00010011011111";
    int len = (int)strlen(word);
    for (int i = 0; i < len; i++) {
        K k = 0;
        for (int j = 0; j < N; j++) if (word[(i + j) % len] == '1') k |= (K)1 << j;
        W w = (W)k | ((W)(word[(i + N) % len] == '1') << N);
        if (!fp_ok(w)) { fprintf(stderr, "word %s is not (%d,%d)-periodic\n", word, P, D); exit(3); }
        if (!inset(s, k)) {
            if (s->n >= SETCAP) { fprintf(stderr, "words too long\n"); exit(3); }
            set_put(s, k);
        }
    }
}

/* one periodic word, or several separated by commas (their cycles' union) */
static void set_from_word(Set *s, const char *words) {
    s->n = 0;
    memset(s->used, 0, sizeof(s->used));
    char *buf = strdup(words), *save = NULL;
    for (char *w = strtok_r(buf, ",", &save); w; w = strtok_r(NULL, ",", &save)) set_add_word(s, w);
    free(buf);
}

static double now(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}

/* ------------------------------------------------------------ prefix */
static K *pre;            /* prefix nodes (BFS layers 1..L) */
static int32_t *prepar;   /* index of parent in pre, -1 for layer 1 */
static uint64_t npre, roots_lo, roots_hi;
static K *srcpar;         /* layer-1 node's source-cycle predecessor */

static _Atomic uint64_t next_root;
static atomic_int hit_flag;
static _Atomic uint64_t total_paths, deepest, deep_count;
static pthread_mutex_t out_mx = PTHREAD_MUTEX_INITIALIZER;


/* ------------------------------------------------------------ deep region
   A node more than --deep D1 below its prefix root goes through a shared
   visited set (insert-only, lock-free open addressing): a node already in
   it is cut.  Below D1 the walk is the plain tree search; past D1 it is a
   search with a visited set, so a cycle off the source (another periodic
   background, whose paths multiply) costs its node count rather than its
   path count.  A node D1 + --deepdfs below its root is handed to a
   breadth-first phase run after the trees, over the same set.  Still
   complete: every node put in the set is expanded by whoever put it there,
   in the trees or in the breadth-first phase.  The outcome distinguishes a
   search that met the deep region (the target is unreachable, but the
   reachable part need not be finite and acyclic) from one that did not. */
static int deep1 = -1, deepdfs = 256;
static int dcap_log = 28;
static K *dkeys;
static _Atomic uint8_t *docc;
static uint64_t dmask_;
static _Atomic uint64_t dcount, ddups, dhand;
static atomic_int dfull;
static inline uint64_t hk(K k) {
    uint64_t z = (uint64_t)k ^ ((uint64_t)(k >> 32 >> 32) * 0xbf58476d1ce4e5b9ULL);
    z ^= z >> 31; z *= 0x94d049bb133111ebULL; z ^= z >> 29; z *= 0xbf58476d1ce4e5b9ULL; z ^= z >> 32;
    return z;
}
/* 1: newly inserted; 0: already there; -1: the set is full */
static int deep_insert(K k) {
    if (atomic_load_explicit(&dfull, memory_order_relaxed)) return -1;
    uint64_t i = hk(k) & dmask_;
    for (;;) {
        uint8_t o = atomic_load_explicit(&docc[i], memory_order_acquire);
        if (o == 0) {
            uint8_t z = 0;
            if (atomic_compare_exchange_strong(&docc[i], &z, 1)) {
                dkeys[i] = k;
                atomic_store_explicit(&docc[i], 2, memory_order_release);
                uint64_t c = atomic_fetch_add(&dcount, 1) + 1;
                if (c > (dmask_ + 1) / 10 * 7) atomic_store(&dfull, 1);
                return 1;
            }
            o = z;
        }
        while (o == 1) o = atomic_load_explicit(&docc[i], memory_order_acquire);
        if (dkeys[i] == k) return 0;
        i = (i + 1) & dmask_;
    }
}
static K *hq; static uint64_t hqn, hqcap;
static pthread_mutex_t hq_mx = PTHREAD_MUTEX_INITIALIZER;
static void hq_push(K k) {
    pthread_mutex_lock(&hq_mx);
    if (hqn == hqcap) { hqcap = hqcap ? 2 * hqcap : 1 << 16; hq = realloc(hq, sizeof(K) * hqcap); }
    hq[hqn++] = k;
    pthread_mutex_unlock(&hq_mx);
}
static int layers_mode, sample_level = -1;
static K bfs_hit_node;
static K *fr, *nx; static uint64_t frn; static _Atomic uint64_t fri, nxn;
static _Atomic uint64_t bfs_nodes;
static void *bfs_worker(void *arg) {
    (void)arg;
    K buf[4096]; int bn = 0;
    for (;;) {
        if (atomic_load(&hit_flag) || atomic_load(&dfull)) break;
        uint64_t a = atomic_fetch_add(&fri, 1024);
        if (a >= frn) break;
        uint64_t b = a + 1024 < frn ? a + 1024 : frn;
        for (uint64_t i = a; i < b; i++) {
            K o[2]; int n = nexts(fr[i], o);
            for (int j = 0; j < n; j++) {
                if (inset(&tgtset, o[j])) {
                    if (returns_ok) { atomic_fetch_add(&returns, 1); continue; }
                    if (!atomic_exchange(&hit_flag, 1)) bfs_hit_node = fr[i];
                    goto out;
                }
                if (inset(&srcset, o[j])) continue;
                if (zero_dead && o[j] == 0) continue;
                if (!layers_mode) {
                    int r = deep_insert(o[j]);
                    if (r < 0) goto out;
                    if (r == 0) { atomic_fetch_add(&ddups, 1); continue; }
                }
                buf[bn++] = o[j];
                if (bn == 4096) { uint64_t at = atomic_fetch_add(&nxn, bn); memcpy(nx + at, buf, sizeof(K) * bn); bn = 0; }
            }
        }
        atomic_fetch_add(&bfs_nodes, b - a);
    }
out:
    if (bn) { uint64_t at = atomic_fetch_add(&nxn, bn); memcpy(nx + at, buf, sizeof(K) * bn); }
    return NULL;
}
static int bfs_levels, bfs_verbose;
static void deep_bfs(int T) {
    fr = hq; frn = hqn; hq = NULL; hqn = hqcap = 0;
    bfs_levels = 0;
    while (frn && !atomic_load(&hit_flag) && !atomic_load(&dfull)) {
        nx = malloc(sizeof(K) * (2 * frn + 8));
        atomic_store(&nxn, 0); atomic_store(&fri, 0);
        pthread_t th[256];
        for (int t = 0; t < T; t++) pthread_create(&th[t], NULL, bfs_worker, NULL);
        for (int t = 0; t < T; t++) pthread_join(th[t], NULL);
        free(fr);
        fr = nx; frn = atomic_load(&nxn);
        bfs_levels++;
        if (bfs_levels == sample_level && frn) {
            for (uint64_t c = 0, q = 0; c < 2000 && q < frn; c++, q = c * (frn / 2000 + 1)) {
                printf("LEVEL-SAMPLE %d ", bfs_levels);
                for (int j = 0; j < N; j++) putchar('0' + (int)((fr[q] >> j) & 1));
                putchar('\n');
            }
            fflush(stdout);
            if (layers_mode) { free(fr); return; }
        }
        if (bfs_verbose) fprintf(stderr, "  bfs level %d: %llu new nodes (set %llu)\n", bfs_levels, (unsigned long long)frn,
                                 (unsigned long long)atomic_load(&dcount));
    }
    free(fr);
}

/* ------------------------------------------------------------ backgrounds
   --find-backgrounds: a path that stays alive far below its root is, in
   these diagrams, a trunk: it follows a cycle (another periodic background
   of period (p, d)) while short-lived bushes hang off it.  Brent's cycle
   detection along the stack (from depth --cyc-min below the root, with
   checkpoints fixed by depth so that backtracking keeps them) finds the
   cycle when the path closes it; its nodes go into a shared set and
   are cut from then on, and its cells are printed.  Cutting them is only a
   way to find them: the certificate is a later run with every background
   found added to SRC (SRC = ether,B1,B2,...), whose NONE says every path
   off ether and the backgrounds ends without reaching the target. */
static int find_bg = 0, cyc_min = 64;
static K *bkeys; static _Atomic uint8_t *bocc; static uint64_t bmask_ = (1u << 22) - 1;
static _Atomic uint64_t bgn, bgnodes;
static pthread_mutex_t bg_mx = PTHREAD_MUTEX_INITIALIZER;
static inline int bg_has(K k) {
    uint64_t i = hk(k) & bmask_;
    for (;;) {
        uint8_t o = atomic_load_explicit(&bocc[i], memory_order_acquire);
        if (o == 0) return 0;
        while (o == 1) o = atomic_load_explicit(&bocc[i], memory_order_acquire);
        if (bkeys[i] == k) return 1;
        i = (i + 1) & bmask_;
    }
}
static void bg_add(K k) {   /* under bg_mx */
    uint64_t i = hk(k) & bmask_;
    while (atomic_load(&bocc[i])) { if (bkeys[i] == k) return; i = (i + 1) & bmask_; }
    atomic_store(&bocc[i], 1);
    bkeys[i] = k;
    atomic_store_explicit(&bocc[i], 2, memory_order_release);
    atomic_fetch_add(&bgnodes, 1);
}
static void bg_found(K *key, int from, int to) {
    pthread_mutex_lock(&bg_mx);
    if (!bg_has(key[to])) {
        if (atomic_load(&bgnodes) + (uint64_t)(to - from) > bmask_ / 2) {
            fprintf(stderr, "background set full\n");
        } else {
            for (int j = from + 1; j <= to; j++) bg_add(key[j]);
            uint64_t n = atomic_fetch_add(&bgn, 1) + 1;
            int L = to - from;
            char *w = malloc(L + 1);
            for (int j = 1; j <= L; j++) {
                int c = !dirrev ? (int)((key[from + j] >> (N - 1)) & 1) : (int)(key[from + j] & 1);
                if (!dirrev) w[j - 1] = '0' + c; else w[L - j] = '0' + c;
            }
            w[L] = 0;
            printf("BACKGROUND %llu length %d %s\n", (unsigned long long)n, L, w);
            fflush(stdout);
            free(w);
        }
    }
    pthread_mutex_unlock(&bg_mx);
}

static void print_cells_rightward(K *path, int L) {
    /* path in rightward order; cells of path[0], then top cell of each */
    for (int j = 0; j < N; j++) putchar('0' + (int)((path[0] >> j) & 1));
    for (int i = 1; i < L; i++) putchar('0' + (int)((path[i] >> (N - 1)) & 1));
    putchar('\n');
}

static void report_path(uint64_t root, K *stk, int sp, K last, const char *what) {
    /* full path: source node, prefix chain to root, stack, last */
    int cap = 200 + sp + 64;
    K *path = malloc(sizeof(K) * (cap + 4096));
    int L = 0;
    /* prefix chain backwards */
    K chain[4096];
    int nc = 0;
    int64_t i = (int64_t)root;
    while (i >= 0 && nc < 4096) { chain[nc++] = pre[i]; if (prepar[i] < 0) break; i = prepar[i]; }
    path[L++] = srcpar[i];
    for (int k = nc - 1; k >= 0; k--) path[L++] = chain[k];
    for (int k = 0; k < sp; k++) path[L++] = stk[k];
    path[L++] = last;
    if (dirrev) for (int a = 0, b = L - 1; a < b; a++, b--) { K t = path[a]; path[a] = path[b]; path[b] = t; }
    printf("%s ", what);
    print_cells_rightward(path, L);
    printf("%s-PATH %d nodes\n", what, L);
    fflush(stdout);
    free(path);
}

static void *worker(void *arg) {
    (void)arg;
    int cap = maxdepth + 8;
    K *stk = malloc(sizeof(K) * cap);
    uint8_t *nb = malloc(cap);          /* next branch index to try */
    K (*kids)[2] = malloc(sizeof(K[2]) * cap);
    uint8_t *nk = malloc(cap);
    uint64_t paths = 0, dmax = 0;
    for (;;) {
        if (atomic_load(&hit_flag)) break;
        uint64_t r = atomic_fetch_add(&next_root, 1);
        if (r >= roots_hi - roots_lo) break;
        uint64_t root = roots_lo + r;
        int sp = 0;
        stk[0] = pre[root];
        sp = 1;
        nb[0] = 0;
        nk[0] = 0;
        /* expand node at depth sp-1 */
        {
            K o[2]; int n = nexts(stk[0], o); int m = 0;
            for (int j = 0; j < n; j++) {
                if (inset(&tgtset, o[j])) {
                    if (returns_ok) { atomic_fetch_add(&returns, 1); continue; }
                    if (!atomic_exchange(&hit_flag, 1)) {
                        pthread_mutex_lock(&out_mx);
                        report_path(root, stk + 1, 0, o[j], "HIT");
                        pthread_mutex_unlock(&out_mx);
                    }
                    goto done;
                }
                if (inset(&srcset, o[j])) continue;
                if (zero_dead && o[j] == 0) continue;
                kids[0][m++] = o[j];
            }
            nk[0] = (uint8_t)m;
        }
        paths++;
        while (sp) {
            int top = sp - 1;
            if (nb[top] >= nk[top]) { sp--; continue; }
            K v = kids[top][nb[top]++];
            if (sp >= maxdepth) {
                /* prune: a cycle off the source, or a very deep tree */
                if (atomic_fetch_add(&deep_count, 1) == 0) {
                    pthread_mutex_lock(&out_mx);
                    printf("DEEP: a path passed depth %d below a prefix root (pruned there); its last 3 nodes' cells:\n", maxdepth);
                    for (int k = sp - 3; k < sp; k++) { printf("  "); for (int j = 0; j < N; j++) putchar('0' + (int)((stk[k] >> j) & 1)); putchar('\n'); }
                    report_path(root, stk + 1, sp - 1, v, "DEEP-PATH");
                    fflush(stdout);
                    pthread_mutex_unlock(&out_mx);
                }
                continue;
            }
            stk[sp] = v; nb[sp] = 0;
            K o[2]; int n = nexts(v, o); int m = 0;
            for (int j = 0; j < n; j++) {
                if (inset(&tgtset, o[j])) {
                    if (returns_ok) { atomic_fetch_add(&returns, 1); continue; }
                    if (!atomic_exchange(&hit_flag, 1)) {
                        pthread_mutex_lock(&out_mx);
                        report_path(root, stk + 1, sp, o[j], "HIT");
                        pthread_mutex_unlock(&out_mx);
                    }
                    goto done;
                }
                if (inset(&srcset, o[j])) continue;
                if (zero_dead && o[j] == 0) continue;
                kids[sp][m++] = o[j];
            }
            nk[sp] = (uint8_t)m;
            sp++;
            paths++;
            if ((uint64_t)sp > dmax) dmax = sp;
        }
    }
done:
    atomic_fetch_add(&total_paths, paths);
    uint64_t cur = atomic_load(&deepest);
    while (dmax > cur && !atomic_compare_exchange_weak(&deepest, &cur, dmax)) {}
    return NULL;
}


/* The same tree search with the light cone kept incrementally: a node's
   space-time trapezoid (row t on cells t .. 2p - 1 - t) is stored by
   absolute position, and a child only adds one cell per row, along the
   cone's edge; both children (new cell 0 and 1) are computed at once in two
   bit lanes.  Same tree, same counts as worker(); about 3x faster. */
static int plain = 0;
/* heavy roots: past --budget paths below one root, its search is dropped
   (its paths uncounted) and the root queued; between passes each queued
   root is expanded breadth-first into many deeper roots, the budget grows
   4x, and the threads go again.  Keeps all threads busy under one huge
   subtree.  Off with the deep region (whose set a dropped search would
   leave half-expanded). */
static uint64_t budget = 1ULL << 27;
static Set vs;   /* --via: windows of the row */
static uint64_t *heavy; static uint64_t nheavy, heavycap;
static pthread_mutex_t heavy_mx = PTHREAD_MUTEX_INITIALIZER;
static void *worker_inc(void *arg) {
    (void)arg;
    int cap = maxdepth + 8;
    int OFF = cap + 2 * N + 8, LEN = 2 * OFF;
    uint8_t *Rm = calloc((size_t)(P + 1) * LEN, 1);
#define RR(t, pos) Rm[(size_t)(t) * LEN + OFF + (pos)]
    K *key = malloc(sizeof(K) * (cap + 1));
    uint8_t *mask = malloc(cap + 1);
    uint8_t *ch = malloc((size_t)(cap + 1) * (P + 1));
    uint64_t paths = 0, dmax = 0;
    for (;;) {
        if (atomic_load(&hit_flag) || atomic_load(&dfull)) break;
        uint64_t r = atomic_fetch_add(&next_root, 1);
        if (r >= roots_hi - roots_lo) break;
        uint64_t root = roots_lo + r;
        K u = pre[root];
        for (int j = 0; j < N; j++) RR(0, j) = ((u >> j) & 1) ? 3 : 0;
        for (int t = 1; t < P; t++)
            for (int pos = t; pos <= N - 1 - t; pos++) {
                uint8_t a = RR(t - 1, pos - 1), b = RR(t - 1, pos), c = RR(t - 1, pos + 1);
                RR(t, pos) = (b | c) & ~(a & b & c) & 3;
            }
        uint64_t paths_at_root = paths; int heavy_said = 0;
        int k = 0;
        key[0] = u;
        int entering = 1;
        for (;;) {
            if (entering) {
                entering = 0;
                if (find_bg && k > cyc_min) {
                    /* Brent's checkpoints by depth, so backtracking keeps them:
                       depth k is compared with t = cyc_min + 2^j - 1, where
                       2^j <= k - cyc_min < 2^(j+1) */
                    int m = k - cyc_min, j = 31 - __builtin_clz((unsigned)m);
                    int t = cyc_min + (1 << j) - 1;
                    if (key[k] == key[t]) { bg_found(key, t, k); mask[k] = 0; goto expanded; }
                }
                if (k >= deep1) {
                    int r = deep_insert(key[k]);
                    if (r < 0) goto done;
                    if (r == 0) { atomic_fetch_add(&ddups, 1); mask[k] = 0; goto expanded; }
                    if (k >= deep1 + deepdfs) {
                        hq_push(key[k]); atomic_fetch_add(&dhand, 1);
                        paths++; mask[k] = 0; goto expanded;
                    }
                }
                paths++;
                if (budget && paths - paths_at_root > budget) {
                    paths = paths_at_root;
                    pthread_mutex_lock(&heavy_mx);
                    if (nheavy == heavycap) { heavycap = heavycap ? 2 * heavycap : 1024; heavy = realloc(heavy, sizeof(uint64_t) * heavycap); }
                    heavy[nheavy++] = root;
                    pthread_mutex_unlock(&heavy_mx);
                    goto next_root;
                }
                if (!heavy_said && paths - paths_at_root > (1ULL << 30)) {
                    heavy_said = 1;
                    fprintf(stderr, "  HEAVY root %llu (over 2^30 paths below it)\n", (unsigned long long)(root - roots_lo));
                }
                if ((uint64_t)k + 1 > dmax) dmax = k + 1;
                uint8_t *c = ch + (size_t)k * (P + 1);
                c[0] = 2;
                uint8_t ref;
                if (!dirrev) {
                    int J = k + N;
                    for (int t = 1; t <= P; t++) {
                        uint8_t a = RR(t - 1, J - t - 1), b = RR(t - 1, J - t), cc = c[t - 1];
                        c[t] = (b | cc) & ~(a & b & cc) & 3;
                    }
                    ref = (P + D == 0) ? 2 : RR(0, J - P - D);
                } else {
                    int J = -(k + 1);
                    for (int t = 1; t <= P; t++) {
                        uint8_t a = c[t - 1], b = RR(t - 1, J + t), cc = RR(t - 1, J + t + 1);
                        c[t] = (b | cc) & ~(a & b & cc) & 3;
                    }
                    ref = (P - D == 0) ? 2 : RR(0, J + P - D);
                }
                uint8_t valid = ~(c[P] ^ ref) & 3, m = 0;
                for (int b = 0; b < 2; b++) {
                    if (!((valid >> b) & 1)) continue;
                    K v = !dirrev ? ((key[k] >> 1) | ((K)b << (N - 1))) : (((key[k] << 1) | (K)b) & MASK);
                    if (inset(&tgtset, v)) {
                        if (returns_ok) { atomic_fetch_add(&returns, 1); continue; }
                        if (!atomic_exchange(&hit_flag, 1)) {
                            pthread_mutex_lock(&out_mx);
                            report_path(root, key + 1, k, v, "HIT");
                            pthread_mutex_unlock(&out_mx);
                        }
                        goto done;
                    }
                    if (inset(&srcset, v)) continue;
                    if (zero_dead && v == 0) continue;
                    if (find_bg && atomic_load_explicit(&bgn, memory_order_relaxed) && bg_has(v)) continue;
                    m |= (uint8_t)(1 << b);
                }
                mask[k] = m;
            }
        expanded:
            if (!mask[k]) {
                if (k == 0) break;
                k--;
                continue;
            }
            int b = (mask[k] & 1) ? 0 : 1;
            mask[k] &= (uint8_t)~(1 << b);
            if (k + 1 >= maxdepth) {
                if (atomic_fetch_add(&deep_count, 1) == 0) {
                    pthread_mutex_lock(&out_mx);
                    printf("DEEP: a path passed depth %d below a prefix root (pruned there); its last 3 nodes' cells:\n", maxdepth);
                    for (int q = k - 2; q <= k; q++) { printf("  "); for (int j = 0; j < N; j++) putchar('0' + (int)((key[q] >> j) & 1)); putchar('\n'); }
                    K v = !dirrev ? ((key[k] >> 1) | ((K)b << (N - 1))) : (((key[k] << 1) | (K)b) & MASK);
                    report_path(root, key + 1, k, v, "DEEP-PATH");
                    fflush(stdout);
                    pthread_mutex_unlock(&out_mx);
                }
                continue;
            }
            uint8_t *c = ch + (size_t)k * (P + 1);
            if (!dirrev) { int J = k + N; for (int t = 0; t < P; t++) RR(t, J - t) = ((c[t] >> b) & 1) ? 3 : 0; }
            else { int J = -(k + 1); for (int t = 0; t < P; t++) RR(t, J + t) = ((c[t] >> b) & 1) ? 3 : 0; }
            key[k + 1] = !dirrev ? ((key[k] >> 1) | ((K)b << (N - 1))) : (((key[k] << 1) | (K)b) & MASK);
            k++;
            entering = 1;
        }
    next_root:;
    }
done:
#undef RR
    atomic_fetch_add(&total_paths, paths);
    uint64_t cur = atomic_load(&deepest);
    while (dmax > cur && !atomic_compare_exchange_weak(&deepest, &cur, dmax)) {}
    free(Rm); free(key); free(mask); free(ch);
    return NULL;
}

static void *progress(void *arg) {
    double t0 = *(double *)arg;
    for (;;) {
        for (int i = 0; i < 300; i++) {
            struct timespec ts = {0, 100000000};
            nanosleep(&ts, NULL);
            if (atomic_load(&next_root) >= roots_hi - roots_lo || atomic_load(&hit_flag)) return NULL;
        }
        fprintf(stderr, "  roots taken %llu / %llu, %.0f s\n", (unsigned long long)atomic_load(&next_root),
                (unsigned long long)(roots_hi - roots_lo), now() - t0);
    }
}

/* Knuth's estimator of the tree size: random root-to-leaf walks below
   random prefix roots; the product of branching factors along a walk is an
   unbiased estimate of the subtree's size.  Gives an expected run time
   before a long run. */
static void estimate(uint64_t walks) {
    uint64_t nroots = roots_hi - roots_lo;
    double sum = 0, sum2 = 0;
    uint64_t x = 0x9e3779b97f4a7c15ULL;
    int maxd = 0;
    for (uint64_t i = 0; i < walks; i++) {
        x ^= x << 13; x ^= x >> 7; x ^= x << 17;
        K u = pre[roots_lo + x % nroots];
        double w = 1, tot = 1;
        int d = 0;
        for (;;) {
            K o[2]; int n = nexts(u, o), m = 0; K kids[2];
            for (int j = 0; j < n; j++) {
                if (inset(&tgtset, o[j]) || inset(&srcset, o[j]) || (zero_dead && o[j] == 0)) continue;
                kids[m++] = o[j];
            }
            if (!m || d > maxdepth) break;
            x ^= x << 13; x ^= x >> 7; x ^= x << 17;
            u = kids[x % m];
            w *= m;
            tot += w;
            d++;
        }
        if (d > maxd) maxd = d;
        sum += tot; sum2 += tot * tot;
    }
    double mean = sum / walks, var = sum2 / walks - mean * mean;
    printf("ESTIMATE %.4g paths below the prefix (+- %.2g, %llu walks over %llu roots, longest walk %d)\n",
           mean * nroots, sqrt(var / walks) * nroots, (unsigned long long)walks, (unsigned long long)nroots, maxd);
}

int main(int argc, char **argv) {
    if (argc < 5) { fprintf(stderr, "usage: dbd p d SRC TGT [--back] [--threads T] [--maxdepth M] [--zero-dead] [--split K]\n"); return 1; }
    P = atoi(argv[1]); D = atoi(argv[2]);
    if (P < 1 || P > MAXP || D > P || D < -P) { fprintf(stderr, "p out of range for this build\n"); return 1; }
    N = 2 * P;
    MASK = (N >= (int)(8 * sizeof(K))) ? ~(K)0 : (((K)1 << N) - 1);
    int T = 1;
    uint64_t split = 0, est_walks = 0, rlo = 0, rhi = 0;
    const char *via = NULL;
    for (int i = 5; i < argc; i++) {
        if (!strcmp(argv[i], "--back")) dirrev = 1;
        else if (!strcmp(argv[i], "--threads")) T = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--maxdepth")) maxdepth = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--zero-dead")) zero_dead = 1;
        else if (!strcmp(argv[i], "--split")) split = strtoull(argv[++i], 0, 10);
        else if (!strcmp(argv[i], "--returns-ok")) returns_ok = 1;
        else if (!strcmp(argv[i], "--plain")) plain = 1;
        else if (!strcmp(argv[i], "--estimate")) est_walks = strtoull(argv[++i], 0, 10);
        else if (!strcmp(argv[i], "--deep")) deep1 = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--deepdfs")) deepdfs = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--deepcap")) dcap_log = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--bfs-verbose")) bfs_verbose = 1;
        else if (!strcmp(argv[i], "--layers")) layers_mode = 1;
        else if (!strcmp(argv[i], "--via")) via = argv[++i];
        else if (!strcmp(argv[i], "--budget")) budget = strtoull(argv[++i], 0, 10);
        else if (!strcmp(argv[i], "--find-backgrounds")) find_bg = 1;
        else if (!strcmp(argv[i], "--cyc-min")) cyc_min = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--sample-level")) sample_level = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--roots")) { rlo = strtoull(argv[++i], 0, 10); rhi = strtoull(argv[++i], 0, 10); }
    }
    if (!split) split = 1ULL << 20;
    set_from_word(&srcset, argv[3]);
    set_from_word(&tgtset, argv[4]);
    if (dirrev) { Set t = srcset; srcset = tgtset; tgtset = t; }
    double t0 = now();
    /* prefix BFS until a layer holds >= split nodes (or the tree ends) */
    uint64_t cap = 1 << 16;
    pre = malloc(sizeof(K) * cap);
    prepar = malloc(sizeof(int32_t) * cap);
    srcpar = malloc(sizeof(K) * cap);
    npre = 0;
    for (int i = 0; i < srcset.n; i++) {
        K o[2]; int n = nexts(srcset.st[i], o);
        for (int j = 0; j < n; j++) {
            if (inset(&tgtset, o[j]) && !inset(&srcset, o[j])) {
                if (returns_ok) { returns++; continue; }
                printf("RESULT (%d,%d) HIT at once: a source node steps onto the target\n", P, D);
                return 0;
            }
            if (inset(&srcset, o[j]) || (zero_dead && o[j] == 0)) continue;
            int dup = 0;
            for (uint64_t k = 0; k < npre; k++) if (pre[k] == o[j]) dup = 1;
            if (dup) continue;
            pre[npre] = o[j]; prepar[npre] = -1; srcpar[npre] = srcset.st[i]; npre++;
        }
    }
    uint64_t lo = 0, hi = npre;
    int depth = 1;
    uint64_t prefix_paths = npre;
    while (hi > lo && hi - lo < split && depth < 1000) {
        for (uint64_t i = lo; i < hi; i++) {
            K o[2]; int n = nexts(pre[i], o);
            for (int j = 0; j < n; j++) {
                if (inset(&tgtset, o[j])) {
                    if (returns_ok) { returns++; continue; }
                    printf("RESULT (%d,%d) HIT in the prefix at depth %d\n", P, D, depth + 1);
                    report_path(i, NULL, 0, o[j], "HIT");
                    return 0;
                }
                if (inset(&srcset, o[j]) || (zero_dead && o[j] == 0)) continue;
                if (npre == cap) { cap *= 2; pre = realloc(pre, sizeof(K) * cap); prepar = realloc(prepar, sizeof(int32_t) * cap); srcpar = realloc(srcpar, sizeof(K) * cap); }
                pre[npre] = o[j]; prepar[npre] = (int32_t)i; npre++;
            }
        }
        lo = hi; hi = npre; depth++;
        prefix_paths += hi - lo;
    }
    roots_lo = lo; roots_hi = hi;
    if (via) {
        /* only the roots that are windows of the given row (a control: the
           search below them must find that row) */
        vs.n = 0; memset(vs.used, 0, sizeof(vs.used));
        int L = (int)strlen(via);
        for (int i = 0; i + N <= L; i++) {
            K k = 0;
            for (int j = 0; j < N; j++) if (via[i + j] == '1') k |= (K)1 << j;
            if (!inset(&vs, k) && vs.n < SETCAP) set_put(&vs, k);
        }
        uint64_t keep0 = npre;
        for (uint64_t i = lo; i < hi; i++) if (inset(&vs, pre[i])) {
            if (npre == cap) { cap *= 2; pre = realloc(pre, sizeof(K) * cap); prepar = realloc(prepar, sizeof(int32_t) * cap); srcpar = realloc(srcpar, sizeof(K) * cap); }
            pre[npre] = pre[i]; prepar[npre] = prepar[i]; if (prepar[i] < 0) srcpar[npre] = srcpar[i]; npre++;
        }
        lo = keep0; hi = npre;
        roots_lo = lo; roots_hi = hi;
        fprintf(stderr, "via: %llu roots are windows of the row\n", (unsigned long long)(hi - lo));
    }
    if (rhi) { roots_lo = lo + rlo; roots_hi = lo + (rhi < hi - lo ? rhi : hi - lo); }
    fprintf(stderr, "prefix: %d layers, %llu roots\n", depth, (unsigned long long)(hi - lo));
    if (est_walks) { estimate(est_walks); return 0; }
    if (layers_mode) {
        /* breadth-first below the chosen roots with no visited set: the
           tree's width level by level (paths, = nodes when it is a tree) */
        hqn = roots_hi - roots_lo; hqcap = hqn;
        hq = malloc(sizeof(K) * hqn);
        memcpy(hq, pre + roots_lo, sizeof(K) * hqn);
        printf("ROOT ");
        for (int j = 0; j < N; j++) putchar('0' + (int)((hq[0] >> j) & 1));
        putchar('\n'); fflush(stdout);
        bfs_verbose = 1;
        deep_bfs(T);
        printf("LAYERS %d levels below the roots, %llu nodes in all%s\n", bfs_levels,
               (unsigned long long)atomic_load(&bfs_nodes), atomic_load(&hit_flag) ? " (stopped at a HIT)" : "");
        return 0;
    }
    if (find_bg) {
        deep1 = -1;
        if (maxdepth < 40000) maxdepth = 40000;
        bkeys = calloc(bmask_ + 1, sizeof(K));
        bocc = calloc(bmask_ + 1, 1);
    }
    if (deep1 < 0 || plain) deep1 = 1 << 30;
    if (deep1 < (1 << 30) && deep1 + deepdfs + 2 >= maxdepth) maxdepth = deep1 + deepdfs + 8;
    if (deep1 < (1 << 30)) {
        dmask_ = (1ULL << dcap_log) - 1;
        dkeys = calloc(dmask_ + 1, sizeof(K));
        docc = calloc(dmask_ + 1, 1);
        if (!dkeys || !docc) { fprintf(stderr, "no memory for the deep set\n"); return 1; }
    }
    atomic_store(&next_root, 0);
    pthread_t th[256];
    if (T > 256) T = 256;
    if (plain || deep1 < (1 << 30)) budget = 0;
    uint64_t expand_paths = 0;
    int pass = 0;
    for (;;) {
        for (int t = 0; t < T; t++) pthread_create(&th[t], NULL, plain ? worker : worker_inc, NULL);
        pthread_t pth;
        pthread_create(&pth, NULL, progress, &t0);
        for (int t = 0; t < T; t++) pthread_join(th[t], NULL);
        pthread_join(pth, NULL);
        if (!nheavy || atomic_load(&hit_flag) || atomic_load(&dfull)) break;
        /* expand the heavy roots breadth-first into new roots */
        pass++;
        uint64_t nh = nheavy; nheavy = 0;
        uint64_t *hv = malloc(sizeof(uint64_t) * nh); memcpy(hv, heavy, sizeof(uint64_t) * nh);
        uint64_t a = npre;
        for (uint64_t q = 0; q < nh; q++) {
            if (npre == cap) { cap *= 2; pre = realloc(pre, sizeof(K) * cap); prepar = realloc(prepar, sizeof(int32_t) * cap); srcpar = realloc(srcpar, sizeof(K) * cap); }
            pre[npre] = pre[hv[q]]; prepar[npre] = prepar[hv[q]]; srcpar[npre] = srcpar[hv[q]]; npre++;
        }
        free(hv);
        uint64_t b = npre;
        int lv = 0;
        while (b > a && b - a < (uint64_t)T * 4096 && lv < 64) {
            for (uint64_t i = a; i < b; i++) {
                expand_paths++;
                K o[2]; int n = nexts(pre[i], o);
                for (int j = 0; j < n; j++) {
                    if (inset(&tgtset, o[j])) {
                        if (returns_ok) { returns++; continue; }
                        printf("RESULT (%d,%d) HIT while splitting heavy roots\n", P, D);
                        report_path(i, NULL, 0, o[j], "HIT");
                        return 0;
                    }
                    if (inset(&srcset, o[j]) || (zero_dead && o[j] == 0)) continue;
                    if (find_bg && atomic_load(&bgn) && bg_has(o[j])) continue;
                    if (via && !inset(&vs, o[j])) continue;   /* the control follows its row */
                    if (npre == cap) { cap *= 2; pre = realloc(pre, sizeof(K) * cap); prepar = realloc(prepar, sizeof(int32_t) * cap); srcpar = realloc(srcpar, sizeof(K) * cap); }
                    pre[npre] = o[j]; prepar[npre] = (int32_t)i; npre++;
                }
            }
            a = b; b = npre; lv++;
        }
        fprintf(stderr, "pass %d: %llu heavy roots split %d levels into %llu roots, budget %llu\n", pass,
                (unsigned long long)nh, lv, (unsigned long long)(b - a), (unsigned long long)(budget * 4));
        budget *= 4;
        roots_lo = a; roots_hi = b;
        atomic_store(&next_root, 0);
    }
    if (hqn && !atomic_load(&hit_flag) && !atomic_load(&dfull)) {
        fprintf(stderr, "deep region: %llu nodes handed to the breadth-first phase\n", (unsigned long long)hqn);
        K sample = hq[0];
        deep_bfs(T);
        printf("DEEP-SAMPLE ");
        for (int j = 0; j < N; j++) putchar('0' + (int)((sample >> j) & 1));
        putchar('\n');
    }
    uint64_t paths = atomic_load(&total_paths) + prefix_paths - (hi - lo) + expand_paths;
    paths += atomic_load(&bfs_nodes) - (bfs_levels ? atomic_load(&dhand) : 0);   /* handed nodes were counted in the trees */
    int deepmet = atomic_load(&dcount) > 0;
    if (deepmet)
        printf("DEEP-REGION %llu nodes in the visited set, %llu revisits cut, %llu handed on, breadth-first phase %d levels\n",
               (unsigned long long)atomic_load(&dcount), (unsigned long long)atomic_load(&ddups),
               (unsigned long long)atomic_load(&dhand), bfs_levels);
    if (atomic_load(&dfull))
        printf("RESULT (%d,%d)%s UNDECIDED: the deep set filled (2^%d slots); paths %llu (%.1f s)\n", P, D,
               dirrev ? " [back]" : "", dcap_log, (unsigned long long)paths, now() - t0);
    else if (atomic_load(&hit_flag) && bfs_levels) {
        printf("RESULT (%d,%d)%s HIT in the breadth-first phase (paths and nodes before it %llu, %.1f s)\n", P, D,
               dirrev ? " [back]" : "", (unsigned long long)paths, now() - t0);
        printf("HIT-NODE ");
        for (int j = 0; j < N; j++) putchar('0' + (int)((bfs_hit_node >> j) & 1));
        putchar('\n');
    } else if (atomic_load(&hit_flag))
        printf("RESULT (%d,%d)%s HIT (paths searched before it %llu, %.1f s)\n", P, D, dirrev ? " [back]" : "",
               (unsigned long long)paths, now() - t0);
    else if (deepmet && !atomic_load(&deep_count))
        printf("RESULT (%d,%d)%s UNREACHABLE: the target is not reachable from the source, but paths passed depth %d "
               "below the prefix (+%d), so the reachable part may hold cycles (see DEEP-REGION); paths and nodes %llu (%.1f s)\n",
               P, D, dirrev ? " [back]" : "", deep1, depth - 1, (unsigned long long)paths, now() - t0);
    else if (atomic_load(&deep_count))
        printf("RESULT (%d,%d)%s UNDECIDED: no hit, but %llu paths passed depth %d and were cut "
               "(a cycle off the source); paths %llu (%.1f s)\n", P, D, dirrev ? " [back]" : "",
               (unsigned long long)atomic_load(&deep_count), maxdepth, (unsigned long long)paths, now() - t0);
    else
        printf("RESULT (%d,%d)%s NONE: every path off the source ends without meeting the target; "
               "paths %llu, deepest %llu below the prefix (+%d) (%.1f s)\n", P, D, dirrev ? " [back]" : "",
               (unsigned long long)paths, (unsigned long long)atomic_load(&deepest), depth - 1, now() - t0);
    if (find_bg) printf("BACKGROUNDS-FOUND %llu (%llu nodes), cut once found: certify with them in SRC\n",
                        (unsigned long long)atomic_load(&bgn), (unsigned long long)atomic_load(&bgnodes));
    if (returns_ok) printf("RETURNS %llu steps onto the target were path ends, not hits\n", (unsigned long long)atomic_load(&returns));
    return 0;
}
