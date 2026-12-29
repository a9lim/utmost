/* dbg.c: complete search of the de Bruijn diagram of F^p = shift^d for
 * Rule 110, by frontier BFS from a periodic "source" component, with an
 * open-addressing hash set as the visited set (about 16 bytes a node, where
 * literature/dbfs.py's numpy arrays used about 270).
 *
 * The diagram (as in literature/debruijn.py): a node is 2p consecutive cells
 * of row 0 (bit j = cell j, left to right); a window w of 2p + 1 cells is an
 * edge u -> v with u = w & (2^2p - 1), v = w >> 1, present iff
 * f^p(w) = w[p - d], i.e. x^p_i = x^0_{i-d} at the window's centre.  The
 * bi-infinite paths are exactly the (p, d)-periodic rows.  A spatially
 * periodic row (ether, a glider stream) is a cycle.
 *
 *   dbg p d SRC TGT [--cap N] [--back] [--comp] [--quiet]
 *
 * SRC and TGT are periodic words (one period, cells left to right), or
 * "ether" for ES = 00010011011111.  The program computes
 *   F = nodes reachable from SRC's cycle (rightward),
 *   B = nodes of F that reach TGT's cycle,
 * and reports the nodes of B that are on neither cycle: with SRC = TGT =
 * ether these are the localized structures of period (p, d) at any width
 * (debruijn.py's question); with SRC != TGT they are the rows that are SRC
 * on the left and TGT on the right, e.g. a stationary gun between a B
 * stream and an A stream.  One witness row is printed.
 *
 * --back runs the same search mirrored in direction (F = nodes that reach
 * TGT, then B = nodes of F reachable from SRC); the answer is the same, the
 * memory may not be.
 *
 * --comp (forward mode): also prunes F \ B to the nodes on bi-infinite paths
 * inside it and prints each strongly connected component with a cycle: the
 * periodic components a row can end in on the right after leaving SRC
 * without ever returning to TGT (for SRC = TGT = ether at d = 0: the wall
 * into zeros, and any stationary gun's emitted stream).  With --back, the
 * same for the left ends of rows that reach TGT without coming from SRC.
 *
 * Build: clang -O3 -march=native -o dbg dbg.c   (p <= 31)
 *        clang -O3 -march=native -DWIDE -o dbgw dbg.c   (p <= 63, 128-bit)
 */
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

static int P, D, N;     /* N = 2P node bits */
static K MASK;

static inline int fp_ok(K w) {
    /* w holds 2P+1 cells; apply the rule P times; compare with cell P-D */
    K x = w;
    for (int k = 0; k < P; k++) {
        K b = x >> 1, c = x >> 2;
        x = (b | c) & ~(x & b & c);
    }
    return (int)(x & 1) == (int)((w >> (P - D)) & 1);
}

/* ------------------------------------------------------------ hash set */
static K *keys;
static uint8_t *fl;      /* bit0 occupied, bit1 in F, bits2-3 F depth mod 3,
                            bit4 in B, bits5-6 B depth mod 3, bit7 seed */
static uint64_t hsize, hmask, hcount, hcap;

static inline uint64_t hh(K k) {
#ifdef WIDE
    uint64_t z = (uint64_t)k ^ ((uint64_t)(k >> 64) * 0xd6e8feb86659fd93ULL);
#else
    uint64_t z = (uint64_t)k;
#endif
    z += 0x9e3779b97f4a7c15ULL;
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

/* slot of k, or the empty slot where it would go (found = 0) */
static inline uint64_t hfind(K k, int *found) {
    uint64_t i = hh(k) & hmask;
    while (fl[i] & 1) {
        if (keys[i] == k) { *found = 1; return i; }
        i = (i + 1) & hmask;
    }
    *found = 0;
    return i;
}

static inline uint64_t hinsert(K k, int *isnew) {
    int f;
    uint64_t i = hfind(k, &f);
    if (!f) {
        if (hcount >= hcap) {
            fprintf(stderr, "visited set passed cap %llu\n",
                    (unsigned long long)hcap);
            printf("RESULT cap-exceeded %llu\n", (unsigned long long)hcap);
            exit(2);
        }
        keys[i] = k;
        fl[i] = 1;
        hcount++;
    }
    *isnew = !f;
    return i;
}

static inline int64_t hget(K k) {
    int f;
    uint64_t i = hfind(k, &f);
    return f ? (int64_t)i : -1;
}

/* ------------------------------------------------------------ edges */
static inline int succs(K u, K out[2]) {
    int n = 0;
    for (int b = 0; b < 2; b++) {
        K w = u | ((K)b << N);
        if (fp_ok(w)) out[n++] = w >> 1;
    }
    return n;
}

static inline int preds(K v, K out[2]) {
    int n = 0;
    for (int b = 0; b < 2; b++) {
        K w = (v << 1) | (K)b;
        if (fp_ok(w)) out[n++] = w & MASK;
    }
    return n;
}

static int dirrev = 0;   /* --back: forward means leftward */
static inline int nexts(K u, K o[2]) { return dirrev ? preds(u, o) : succs(u, o); }
static inline int prevs(K u, K o[2]) { return dirrev ? succs(u, o) : preds(u, o); }

/* ------------------------------------------------------------ words */
typedef struct { int len; char *w; K *nodes; int nn; } Cyc;

static void cyc_from_word(Cyc *c, const char *word) {
    if (!strcmp(word, "ether")) word = "00010011011111";
    c->len = (int)strlen(word);
    c->w = strdup(word);
    c->nodes = malloc(sizeof(K) * c->len);
    c->nn = 0;
    for (int s = 0; s < c->len; s++) {
        K k = 0;
        for (int j = 0; j < N; j++)
            if (word[(s + j) % c->len] == '1') k |= (K)1 << j;
        int dup = 0;
        for (int i = 0; i < c->nn; i++) if (c->nodes[i] == k) dup = 1;
        if (!dup) c->nodes[c->nn++] = k;
        /* check the window starting at s */
        K w = k;
        if (word[(s + N) % c->len] == '1') w |= (K)1 << N;
        if (!fp_ok(w)) {
            fprintf(stderr, "word %s is not (%d,%d)-periodic (window %d)\n",
                    word, P, D, s);
            exit(3);
        }
    }
}

static int in_cyc(Cyc *c, K k) {
    for (int i = 0; i < c->nn; i++) if (c->nodes[i] == k) return 1;
    return 0;
}

static void print_node_cells(K k, FILE *f) {
    for (int j = 0; j < N; j++) fputc((int)((k >> j) & 1) + '0', f);
}

static double now(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}

/* ------------------------------------------------------------ main */
static uint32_t *par, *bpar;   /* BFS parents (slot), when --wit */

static void print_path(K *path, int L) {
    printf("WITNESS ");
    print_node_cells(path[0], stdout);
    for (int i = 1; i < L; i++) putchar((int)((path[i] >> (N - 1)) & 1) + '0');
    printf("\n");
}

/* alive-set adjacency for the component analysis */
static uint8_t *dead;         /* 1 = not in the alive set */
static uint32_t *idx_of;      /* slot -> compact index + 1 (0 = none) */
static uint32_t *slot_of;

static int alive_nexts(uint32_t ci, uint32_t out[2]) {
    K o[2];
    int n = nexts(keys[slot_of[ci]], o), m = 0;
    for (int j = 0; j < n; j++) {
        int64_t t = hget(o[j]);
        if (t >= 0 && !dead[t]) out[m++] = idx_of[t] - 1;
    }
    return m;
}

int main(int argc, char **argv) {
    if (argc < 5) {
        fprintf(stderr, "usage: dbg p d SRC TGT [--cap N] [--back] [--comp] [--wit]\n");
        return 1;
    }
    P = atoi(argv[1]);
    D = atoi(argv[2]);
    if (P < 1 || P > MAXP || D > P || D < -P) {
        fprintf(stderr, "p out of range for this build\n");
        return 1;
    }
    N = 2 * P;
    MASK = (N >= (int)(8 * sizeof(K))) ? ~(K)0 : (((K)1 << N) - 1);
    uint64_t cap = 50000000;
    int comp = 0, quiet = 0, wit = 0;
    for (int i = 5; i < argc; i++) {
        if (!strcmp(argv[i], "--cap")) cap = strtoull(argv[++i], 0, 10);
        else if (!strcmp(argv[i], "--back")) dirrev = 1;
        else if (!strcmp(argv[i], "--comp")) comp = 1;
        else if (!strcmp(argv[i], "--wit")) wit = 1;
        else if (!strcmp(argv[i], "--quiet")) quiet = 1;
    }
    Cyc src, tgt;
    cyc_from_word(&src, argv[3]);
    cyc_from_word(&tgt, argv[4]);
    if (dirrev) { Cyc t = src; src = tgt; tgt = t; }  /* BFS starts at TGT */
    hcap = cap;
    hsize = 1;
    while (hsize < cap + cap / 3 + 64) hsize <<= 1;
    hmask = hsize - 1;
    if (hsize > 0xffffffffULL) { fprintf(stderr, "table too big for u32 slots\n"); return 1; }
    keys = malloc(sizeof(K) * hsize);
    fl = calloc(hsize, 1);
    uint32_t *q = malloc(sizeof(uint32_t) * (cap + 64));
    if (wit) { par = malloc(sizeof(uint32_t) * hsize); bpar = malloc(sizeof(uint32_t) * hsize); }
    if (!keys || !fl || !q || (wit && (!par || !bpar))) { fprintf(stderr, "alloc failed\n"); return 1; }
    double t0 = now();

    /* BFS (rightward, or leftward with --back) from the source cycle */
    uint64_t qh = 0, qt = 0;
    int isnew;
    for (int i = 0; i < src.nn; i++) {
        uint64_t s = hinsert(src.nodes[i], &isnew);
        if (isnew) { fl[s] |= 2 | 0x80; q[qt++] = (uint32_t)s; if (wit) par[s] = (uint32_t)s; }
    }
    uint64_t layer_end = qt, depth = 0;
    while (qh < qt) {
        if (qh == layer_end) { depth++; layer_end = qt; }
        uint64_t s = q[qh++];
        K o[2];
        int n = nexts(keys[s], o);
        for (int j = 0; j < n; j++) {
            uint64_t t = hinsert(o[j], &isnew);
            if (isnew) {
                fl[t] |= 2;
                q[qt++] = (uint32_t)t;
                if (wit) par[t] = (uint32_t)s;
            }
        }
        if (!quiet && (qh & ((1 << 26) - 1)) == 0)
            fprintf(stderr, "  F %llu nodes, depth %llu, %.0f s\n",
                    (unsigned long long)qt, (unsigned long long)depth, now() - t0);
    }
    uint64_t Fsize = qt;
    int tgt_in = 0;
    for (int i = 0; i < tgt.nn; i++) if (hget(tgt.nodes[i]) >= 0) tgt_in++;
    printf("(p, d) = (%d, %d)%s: F = %llu nodes (start cycle %d nodes), "
           "depth %llu, end-cycle nodes in F %d/%d (%.1f s)\n",
           P, D, dirrev ? " [back]" : "", (unsigned long long)Fsize, src.nn,
           (unsigned long long)depth, tgt_in, tgt.nn, now() - t0);
    fflush(stdout);

    /* reverse BFS from the end cycle, restricted to F */
    uint32_t *bq = malloc(sizeof(uint32_t) * (Fsize + 64));
    uint64_t bh = 0, bt = 0;
    for (int i = 0; i < tgt.nn; i++) {
        int64_t s = hget(tgt.nodes[i]);
        if (s >= 0 && !(fl[s] & 0x10)) { fl[s] |= 0x10; bq[bt++] = (uint32_t)s; if (wit) bpar[s] = (uint32_t)s; }
    }
    while (bh < bt) {
        uint64_t s = bq[bh++];
        K o[2];
        int n = prevs(keys[s], o);
        for (int j = 0; j < n; j++) {
            int64_t t = hget(o[j]);
            if (t >= 0 && !(fl[t] & 0x10)) {
                fl[t] |= 0x10;
                bq[bt++] = (uint32_t)t;
                if (wit) bpar[t] = (uint32_t)s;
            }
        }
    }
    uint64_t Bsize = bt, inner = 0;
    int64_t w0 = -1;
    for (uint64_t i = 0; i < bt; i++) {
        K k = keys[bq[i]];
        if (!in_cyc(&src, k) && !in_cyc(&tgt, k)) {
            inner++;
            if (w0 < 0) w0 = bq[i];
        }
    }
    printf("RESULT (%d,%d) %llu nodes on start-to-end paths off both cycles; "
           "F %llu, B %llu (%.1f s)\n", P, D, (unsigned long long)inner,
           (unsigned long long)Fsize, (unsigned long long)Bsize, now() - t0);
    fflush(stdout);

    if (w0 >= 0 && wit) {
        int cp = 1 << 24, na = 0, nb = 0;
        K *pa = malloc(sizeof(K) * cp), *pb = malloc(sizeof(K) * cp);
        uint64_t s = (uint64_t)w0;
        pa[na++] = keys[s];
        while (par[s] != s && na < cp) { s = par[s]; pa[na++] = keys[s]; }
        s = (uint64_t)w0;
        while (bpar[s] != s && nb < cp) { s = bpar[s]; pb[nb++] = keys[s]; }
        int L = na + nb;
        K *path = malloc(sizeof(K) * L);
        for (int i = 0; i < na; i++) path[i] = pa[na - 1 - i];
        for (int i = 0; i < nb; i++) path[na + i] = pb[i];
        if (dirrev)
            for (int i = 0; i < L / 2; i++) { K t = path[i]; path[i] = path[L - 1 - i]; path[L - 1 - i] = t; }
        print_path(path, L);
        printf("WITNESS-PATH %d nodes\n", L);
    } else if (w0 >= 0) {
        printf("(rerun with --wit for a witness row)\n");
    }

    if (comp) {
        /* F \ B is closed under BFS-direction successors.  Prune it to the
           nodes with infinite paths both ways inside it, then list its
           strongly connected components that hold a cycle. */
        dead = calloc(hsize, 1);
        uint8_t *cnt = calloc(hsize, 1);
        uint32_t *stk = malloc(sizeof(uint32_t) * (Fsize + 64));
        uint64_t sp = 0, alive = 0;
        for (uint64_t i = 0; i < hsize; i++) if (!(fl[i] & 1)) dead[i] = 1;
        for (uint64_t i = 0; i < Fsize; i++) {
            uint64_t s = q[i];
            if (fl[s] & 0x10) { dead[s] = 1; continue; }
            K o[2];
            cnt[s] = (uint8_t)nexts(keys[s], o);
            alive++;
            if (!cnt[s]) { dead[s] = 1; stk[sp++] = (uint32_t)s; alive--; }
        }
        while (sp) {
            uint64_t s = stk[--sp];
            K o[2];
            int n = prevs(keys[s], o);
            for (int j = 0; j < n; j++) {
                int64_t t = hget(o[j]);
                if (t < 0 || dead[t]) continue;
                if (!--cnt[t]) { dead[t] = 1; stk[sp++] = (uint32_t)t; alive--; }
            }
        }
        printf("COMP F\\B nodes with an infinite onward path: %llu\n", (unsigned long long)alive);
        for (uint64_t i = 0; i < Fsize; i++) {
            uint64_t s = q[i];
            if (dead[s]) continue;
            K o[2];
            int n = prevs(keys[s], o), c = 0;
            for (int j = 0; j < n; j++) { int64_t t = hget(o[j]); if (t >= 0 && !dead[t]) c++; }
            cnt[s] = (uint8_t)c;
        }
        for (uint64_t i = 0; i < Fsize; i++) {
            uint64_t s = q[i];
            if (!dead[s] && !cnt[s]) { dead[s] = 1; stk[sp++] = (uint32_t)s; alive--; }
        }
        while (sp) {
            uint64_t s = stk[--sp];
            K o[2];
            int n = nexts(keys[s], o);
            for (int j = 0; j < n; j++) {
                int64_t t = hget(o[j]);
                if (t < 0 || dead[t]) continue;
                if (!--cnt[t]) { dead[t] = 1; stk[sp++] = (uint32_t)t; alive--; }
            }
        }
        printf("COMP F\\B nodes on bi-infinite paths inside it: %llu\n", (unsigned long long)alive);
        if (alive > 200000000ULL) { printf("COMP too many for Tarjan\n"); goto done; }
        idx_of = calloc(hsize, sizeof(uint32_t));
        slot_of = malloc(sizeof(uint32_t) * (alive + 1));
        uint32_t na = 0;
        for (uint64_t i = 0; i < Fsize; i++) { uint64_t s = q[i]; if (!dead[s]) { slot_of[na] = (uint32_t)s; idx_of[s] = ++na; } }
        /* iterative Tarjan */
        uint32_t *ix = malloc(sizeof(uint32_t) * na), *lo = malloc(sizeof(uint32_t) * na);
        uint8_t *on = calloc(na, 1);
        uint32_t *ts = malloc(sizeof(uint32_t) * na);   /* Tarjan stack */
        uint32_t *cs = malloc(sizeof(uint32_t) * na);   /* call stack: node */
        uint8_t *ce = malloc(na);                       /* call stack: edge no */
        for (uint32_t i = 0; i < na; i++) ix[i] = 0xffffffffu;
        uint32_t counter = 0, tsp = 0, nscc = 0, nbig = 0;
        for (uint32_t r = 0; r < na; r++) {
            if (ix[r] != 0xffffffffu) continue;
            uint32_t csp = 0;
            cs[csp] = r; ce[csp] = 0; csp++;
            ix[r] = lo[r] = counter++; ts[tsp++] = r; on[r] = 1;
            while (csp) {
                uint32_t v = cs[csp - 1];
                uint32_t o[2];
                int m = alive_nexts(v, o);
                if (ce[csp - 1] < m) {
                    uint32_t w = o[ce[csp - 1]++];
                    if (ix[w] == 0xffffffffu) {
                        ix[w] = lo[w] = counter++; ts[tsp++] = w; on[w] = 1;
                        cs[csp] = w; ce[csp] = 0; csp++;
                    } else if (on[w] && ix[w] < lo[v]) lo[v] = ix[w];
                } else {
                    csp--;
                    if (csp && lo[v] < lo[cs[csp - 1]]) lo[cs[csp - 1]] = lo[v];
                    if (lo[v] == ix[v]) {
                        /* pop an SCC */
                        uint32_t sz = 0, top = tsp;
                        while (1) { uint32_t w = ts[--tsp]; on[w] = 0; sz++; if (w == v) break; }
                        /* does it hold a cycle? size > 1, or a self-loop */
                        int cyc = sz > 1;
                        if (!cyc) { uint32_t o2[2]; int m2 = alive_nexts(v, o2); for (int j = 0; j < m2; j++) if (o2[j] == v) cyc = 1; }
                        nscc++;
                        if (cyc) {
                            nbig++;
                            /* one cycle inside the SCC: walk from v staying in it */
                            uint8_t *inS = calloc(na, 1);
                            for (uint32_t k2 = tsp; k2 < top; k2++) inS[ts[k2]] = 1;
                            uint32_t *pos = malloc(sizeof(uint32_t) * sz);
                            uint32_t *wk = malloc(sizeof(uint32_t) * (sz + 1));
                            /* walk until a repeat */
                            uint32_t cur = v, L = 0;
                            uint8_t *mk = calloc(na, 1);
                            while (!mk[cur]) {
                                mk[cur] = 1; pos[0] = 0; wk[L++] = cur;
                                uint32_t o2[2]; int m2 = alive_nexts(cur, o2), mv = 0;
                                for (int j = 0; j < m2 && !mv; j++) if (inS[o2[j]]) { cur = o2[j]; mv = 1; }
                            }
                            uint32_t st0 = 0;
                            while (wk[st0] != cur) st0++;
                            uint32_t clen = L - st0;
                            printf("SCC size %u, a cycle of length %u: ", sz, clen);
                            if (clen <= 2000) {
                                char *cells = malloc(clen + 1);
                                for (uint32_t k2 = 0; k2 < clen; k2++) {
                                    K k = keys[slot_of[wk[st0 + k2]]];
                                    cells[k2] = dirrev ? (char)('0' + (int)(k & 1)) : (char)('0' + (int)((k >> (N - 1)) & 1));
                                }
                                cells[clen] = 0;
                                if (dirrev) for (uint32_t a = 0, b = clen - 1; a < b; a++, b--) { char t = cells[a]; cells[a] = cells[b]; cells[b] = t; }
                                printf("%s\n", cells);
                                free(cells);
                            } else printf("(long)\n");
                            free(inS); free(pos); free(wk); free(mk);
                        }
                    }
                }
            }
        }
        printf("COMP %u SCCs, %u with a cycle\n", nscc, nbig);
    }
done:
    printf("TIME %.1f s, table %llu slots\n", now() - t0, (unsigned long long)hsize);
    return 0;
}
