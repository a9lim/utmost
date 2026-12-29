/* dbc.c: the de Bruijn search of dbg.c in the column formulation.
 *
 * A (p, d)-periodic row of Rule 110 is the same thing as a space-time
 * pattern on the cylinder Z^2 / <(p, d)>.  Cut the cylinder into sheared
 * columns: column c holds the cells (t, c + s(t)), t = 0 .. p - 1, with
 * s(t) = floor(d t / p), so s(p) = d and row p of column c is row 0 of
 * column c again (each column is a cyclic word of p cells).  The rule
 *     x(t + 1, j) = f(x(t, j - 1), x(t, j), x(t, j + 1))
 * then involves three consecutive columns c - 1, c, c + 1 at row t, and its
 * target cell lies in column c - step(t) with step(t) = s(t + 1) - s(t) in
 * {-1, 0, 1}.  So a row is a bi-infinite walk in the graph whose states are
 * pairs of columns (A, B) = (c - 1, c) and whose edges (A, B) -> (B, C) are
 * the columns C meeting the p constraints of the triple (A, B, C).  The
 * walks are in bijection with the (p, d)-periodic rows, as in the window
 * diagram, but a state forgets the row-0 cells the window diagram carries
 * beyond the cut, so far fewer states are reachable (it pays for that with
 * up to 2^k successors a state).
 *
 *   dbc p d SRC TGT [--cap N] [--comp] [--wit] [--quiet]
 *
 * SRC, TGT: periodic words (one spatial period of row 0, cells left to
 * right) or "ether".  As dbg.c: F = states reachable rightward from SRC's
 * cycle, B = states of F from which TGT's cycle is reachable; the result is
 * the number of states of B on neither cycle, with a witness row (--wit).
 * B is found by rescanning F (a state joins when a successor is in B), so
 * no predecessor enumeration is needed.  --comp: Tarjan on F \ B, listing
 * the strongly connected components that hold a cycle (for SRC = TGT =
 * ether at d = 0, the right ends a row can have after leaving ether for
 * good: the wall into zeros, and any stationary gun's stream).
 *
 * Build: clang -O3 -march=native -o dbc dbc.c        (p <= 32)
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef uint64_t K;
static int P, D;
static uint32_t CM;          /* column mask */
static int stepv[64];        /* s(t+1) - s(t) */

static inline int f110(int a, int b, int c) { return (b | c) & !(a & b & c); }

static double now(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}

/* ------------------------------------------------------------ successors */
/* all C with (A, B, C) valid; returns count, writes up to max into out */
static int nsucc_overflow = 0;
static int succ_cols(uint32_t A, uint32_t B, uint32_t *out, int max) {
    /* DFS over t with C bits; forced[t] from a C-step at t-1 */
    int n = 0;
    /* iterative DFS: stack of (t, Cbits, Ct value) */
    struct { int t; uint32_t C; } st[2 * 64 + 4];
    int sp = 0;
    /* C[0]: free unless forced by the wrap (handled at the end) */
    st[sp].t = 0; st[sp].C = 0; sp++;
    st[sp].t = 0; st[sp].C = 1; sp++;
    while (sp) {
        sp--;
        int t = st[sp].t;
        uint32_t C = st[sp].C;     /* bits 0..t assigned */
        for (;;) {
            int a = (A >> t) & 1, b = (B >> t) & 1, c = (C >> t) & 1;
            int v = f110(a, b, c);
            int t1 = (t + 1) % P;
            int ok = 1, forced = -1;
            if (stepv[t] == 0) ok = (v == (int)((B >> t1) & 1));
            else if (stepv[t] == 1) ok = (v == (int)((A >> t1) & 1));
            else forced = v;                  /* C[t+1] = v */
            if (!ok) break;
            if (t == P - 1) {
                if (forced >= 0 && forced != (int)(C & 1)) break;
                if (n < max) out[n] = C; else nsucc_overflow = 1;
                n++;
                break;
            }
            if (forced >= 0) { C |= (uint32_t)forced << (t + 1); t++; continue; }
            /* branch on C[t+1] */
            st[sp].t = t + 1; st[sp].C = C | (1u << (t + 1)); sp++;
            t++;  /* continue with C[t+1] = 0 */
        }
    }
    return n;
}

#define MAXS (1 << 16)
static uint32_t sbuf[MAXS];

static inline int succs(K s, K *out, int max) {
    uint32_t A = (uint32_t)(s >> P), B = (uint32_t)(s & CM);
    int n = succ_cols(A, B, sbuf, MAXS);
    if (n > MAXS) { fprintf(stderr, "too many successors\n"); exit(4); }
    int m = 0;
    for (int i = 0; i < n && m < max; i++) out[m++] = ((K)B << P) | sbuf[i];
    return m;
}

/* ------------------------------------------------------------ hash set */
static K *keys;
static uint8_t *fl;      /* bit0 occupied, bit1 seed, bit4 in B */
static uint64_t hsize, hcount, hcap;

static inline uint64_t hh(K k) {
    uint64_t z = k + 0x9e3779b97f4a7c15ULL;
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}
static inline uint64_t slot0(K k) { return (uint64_t)(((unsigned __int128)hh(k) * hsize) >> 64); }

static inline uint64_t hfind(K k, int *found) {
    uint64_t i = slot0(k);
    while (fl[i] & 1) {
        if (keys[i] == k) { *found = 1; return i; }
        if (++i == hsize) i = 0;
    }
    *found = 0;
    return i;
}
static inline uint64_t hinsert(K k, int *isnew) {
    int f;
    uint64_t i = hfind(k, &f);
    if (!f) {
        if (hcount >= hcap) {
            printf("RESULT cap-exceeded %llu\n", (unsigned long long)hcap);
            exit(2);
        }
        keys[i] = k; fl[i] = 1; hcount++;
    }
    *isnew = !f;
    return i;
}
static inline int64_t hget(K k) { int f; uint64_t i = hfind(k, &f); return f ? (int64_t)i : -1; }

/* ------------------------------------------------------------ words */
typedef struct { int len; K *st; int ns; } Cyc;

static uint32_t column_of(const char *row, int len, int c) {
    /* column c of the (p, d)-periodic row whose row 0 is `row` repeated:
       evolve a long stretch and read cells (t, c + s(t)) */
    int W = len * (2 + (4 * P) / len + 2) + 4 * P + 8;
    int off = W / 2;   /* cell 0 of row 0 at index off */
    char *x = malloc(W), *y = malloc(W);
    for (int i = 0; i < W; i++) x[i] = row[(((i - off) % len) + len) % len] - '0';
    uint32_t col = 0;
    for (int t = 0; t < P; t++) {
        int s = (int)((long)D * t >= 0 ? ((long)D * t) / P : -((-(long)D * t + P - 1) / P));
        int j = off + c + s;
        if (x[j]) col |= 1u << t;
        for (int i = 1; i < W - 1; i++) y[i] = (char)f110(x[i - 1], x[i], x[i + 1]);
        y[0] = y[W - 1] = 0;
        char *tmp = x; x = y; y = tmp;
    }
    free(x); free(y);
    return col;
}

static void cyc_from_word(Cyc *cy, const char *word) {
    if (!strcmp(word, "ether")) word = "00010011011111";
    int len = (int)strlen(word);
    cy->len = len;
    cy->st = malloc(sizeof(K) * len);
    cy->ns = 0;
    uint32_t *cols = malloc(sizeof(uint32_t) * (len + 2));
    for (int c = 0; c < len + 2; c++) cols[c] = column_of(word, len, c);
    for (int c = 0; c < len; c++) {
        /* check the triple (c, c+1, c+2) */
        uint32_t out[MAXS];
        int n = succ_cols(cols[c], cols[c + 1], out, MAXS), ok = 0;
        for (int i = 0; i < n; i++) if (out[i] == cols[c + 2]) ok = 1;
        if (!ok) { fprintf(stderr, "word %s is not (%d,%d)-periodic at column %d\n", word, P, D, c); exit(3); }
        K s = ((K)cols[c] << P) | cols[c + 1];
        int dup = 0;
        for (int i = 0; i < cy->ns; i++) if (cy->st[i] == s) dup = 1;
        if (!dup) cy->st[cy->ns++] = s;
    }
    free(cols);
}
static int in_cyc(Cyc *c, K k) { for (int i = 0; i < c->ns; i++) if (c->st[i] == k) return 1; return 0; }

/* row-0 cell of the newest column of a state, for printing rows: the
   column's row-0 cell is cell c + s(0) = c of row 0 */
static inline int row0(K s) { return (int)(s & 1); }

/* ------------------------------------------------------------ main */
int main(int argc, char **argv) {
    if (argc < 5) { fprintf(stderr, "usage: dbc p d SRC TGT [--cap N] [--comp] [--wit]\n"); return 1; }
    P = atoi(argv[1]); D = atoi(argv[2]);
    if (P < 1 || P > 32 || D > P || D < -P) { fprintf(stderr, "p out of range\n"); return 1; }
    CM = P == 32 ? 0xffffffffu : ((1u << P) - 1);
    for (int t = 0; t < P; t++) {
        long a = (long)D * t, b = (long)D * (t + 1);
        long sa = a >= 0 ? a / P : -((-a + P - 1) / P);
        long sb = b >= 0 ? b / P : -((-b + P - 1) / P);
        stepv[t] = (int)(sb - sa);
    }
    uint64_t cap = 50000000;
    int comp = 0, wit = 0, quiet = 0;
    for (int i = 5; i < argc; i++) {
        if (!strcmp(argv[i], "--cap")) cap = strtoull(argv[++i], 0, 10);
        else if (!strcmp(argv[i], "--comp")) comp = 1;
        else if (!strcmp(argv[i], "--wit")) wit = 1;
        else if (!strcmp(argv[i], "--quiet")) quiet = 1;
    }
    Cyc src, tgt;
    cyc_from_word(&src, argv[3]);
    cyc_from_word(&tgt, argv[4]);
    hcap = cap;
    hsize = cap + cap / 4 + 1024;
    keys = malloc(sizeof(K) * hsize);
    fl = calloc(hsize, 1);
    uint32_t *q = malloc(sizeof(uint32_t) * (cap + 64));
    uint32_t *par = wit ? malloc(sizeof(uint32_t) * hsize) : NULL;
    if (!keys || !fl || !q || (wit && !par)) { fprintf(stderr, "alloc failed\n"); return 1; }
    if (hsize > 0xffffffffULL) { fprintf(stderr, "table too big\n"); return 1; }
    double t0 = now();
    uint64_t qh = 0, qt = 0, maxdeg = 0, edges = 0;
    int isnew;
    for (int i = 0; i < src.ns; i++) {
        uint64_t s = hinsert(src.st[i], &isnew);
        if (isnew) { fl[s] |= 2; q[qt++] = (uint32_t)s; if (wit) par[s] = (uint32_t)s; }
    }
    static K o[MAXS];
    uint64_t layer_end = qt, depth = 0;
    while (qh < qt) {
        if (qh == layer_end) { depth++; layer_end = qt; }
        uint64_t s = q[qh++];
        int n = succs(keys[s], o, MAXS);
        edges += n;
        if ((uint64_t)n > maxdeg) maxdeg = n;
        for (int j = 0; j < n; j++) {
            uint64_t t = hinsert(o[j], &isnew);
            if (isnew) { q[qt++] = (uint32_t)t; if (wit) par[t] = (uint32_t)s; }
        }
        if (!quiet && (qh & ((1 << 24) - 1)) == 0)
            fprintf(stderr, "  F %llu states, depth %llu, %.0f s\n", (unsigned long long)qt, (unsigned long long)depth, now() - t0);
    }
    uint64_t Fsize = qt;
    int tgt_in = 0;
    for (int i = 0; i < tgt.ns; i++) if (hget(tgt.st[i]) >= 0) tgt_in++;
    printf("(p, d) = (%d, %d) columns: F = %llu states (start cycle %d), depth %llu, "
           "edges %llu, max out-degree %llu, end-cycle states in F %d/%d (%.1f s)\n",
           P, D, (unsigned long long)Fsize, src.ns, (unsigned long long)depth,
           (unsigned long long)edges, (unsigned long long)maxdeg, tgt_in, tgt.ns, now() - t0);
    fflush(stdout);

    /* B by rescanning: layer k = states whose successors reach B_{k-1} */
    uint32_t *blayer = NULL;
    if (wit) blayer = malloc(sizeof(uint32_t) * hsize);
    uint64_t Bsize = 0;
    for (int i = 0; i < tgt.ns; i++) {
        int64_t s = hget(tgt.st[i]);
        if (s >= 0) { fl[s] |= 0x10; Bsize++; if (wit) blayer[s] = 0; }
    }
    uint32_t layer = 0;
    for (;;) {
        layer++;
        uint64_t added = 0;
        /* collect first, then mark, so layers are exact */
        uint32_t *newb = NULL; uint64_t nn = 0, ncap = 0;
        for (uint64_t i = 0; i < Fsize; i++) {
            uint64_t s = q[i];
            if (fl[s] & 0x10) continue;
            int n = succs(keys[s], o, MAXS);
            for (int j = 0; j < n; j++) {
                int64_t t = hget(o[j]);
                if (t >= 0 && (fl[t] & 0x10)) {
                    if (nn == ncap) { ncap = ncap ? 2 * ncap : 1024; newb = realloc(newb, sizeof(uint32_t) * ncap); }
                    newb[nn++] = (uint32_t)s;
                    break;
                }
            }
        }
        for (uint64_t i = 0; i < nn; i++) { fl[newb[i]] |= 0x10; if (wit) blayer[newb[i]] = layer; }
        added = nn;
        free(newb);
        Bsize += added;
        if (!added) break;
        if (!quiet) fprintf(stderr, "  B layer %u: +%llu\n", layer, (unsigned long long)added);
    }
    uint64_t inner = 0;
    int64_t w0 = -1;
    for (uint64_t i = 0; i < Fsize; i++) {
        uint64_t s = q[i];
        if (!(fl[s] & 0x10)) continue;
        if (!in_cyc(&src, keys[s]) && !in_cyc(&tgt, keys[s])) { inner++; if (w0 < 0) w0 = s; }
    }
    printf("RESULT (%d,%d) %llu states on start-to-end paths off both cycles; F %llu, B %llu (%.1f s)\n",
           P, D, (unsigned long long)inner, (unsigned long long)Fsize, (unsigned long long)Bsize, now() - t0);
    fflush(stdout);
    if (w0 >= 0 && wit) {
        /* back to the source by parents, on to the target by B layers */
        int cp = 1 << 22, na = 0, nb = 0;
        K *pa = malloc(sizeof(K) * cp), *pb = malloc(sizeof(K) * cp);
        uint64_t s = (uint64_t)w0;
        pa[na++] = keys[s];
        while (par[s] != s && na < cp) { s = par[s]; pa[na++] = keys[s]; }
        s = (uint64_t)w0;
        while (blayer[s] > 0 && nb < cp) {
            int n = succs(keys[s], o, MAXS), mv = 0;
            for (int j = 0; j < n && !mv; j++) {
                int64_t t = hget(o[j]);
                if (t >= 0 && (fl[t] & 0x10) && blayer[t] == blayer[s] - 1) { s = (uint64_t)t; pb[nb++] = keys[s]; mv = 1; }
            }
            if (!mv) { fprintf(stderr, "witness walk stuck\n"); break; }
        }
        /* add one more lap of the target cycle so the row ends in it */
        printf("WITNESS ");
        /* row 0 cells: column A of the first state, then B, then each new column */
        K first = pa[na - 1];
        putchar('0' + (int)((first >> P) & 1));
        putchar('0' + row0(first));
        for (int i = na - 2; i >= 0; i--) putchar('0' + row0(pa[i]));
        for (int i = 0; i < nb; i++) putchar('0' + row0(pb[i]));
        printf("\nWITNESS-PATH %d states\n", na + nb);
    } else if (w0 >= 0) printf("(rerun with --wit for a witness row)\n");

    if (comp) {
        /* iterative Tarjan over F \ B */
        uint64_t nA = 0;
        uint32_t *idx = calloc(hsize, sizeof(uint32_t));   /* slot -> index+1 */
        uint32_t *slot = malloc(sizeof(uint32_t) * (Fsize + 1));
        for (uint64_t i = 0; i < Fsize; i++) { uint64_t s = q[i]; if (!(fl[s] & 0x10)) { slot[nA] = (uint32_t)s; idx[s] = (uint32_t)++nA; } }
        printf("COMP F\\B: %llu states\n", (unsigned long long)nA);
        uint32_t *ix = malloc(sizeof(uint32_t) * nA), *lo = malloc(sizeof(uint32_t) * nA);
        uint8_t *on = calloc(nA, 1);
        uint32_t *ts = malloc(sizeof(uint32_t) * nA), *cs = malloc(sizeof(uint32_t) * nA), *ce = malloc(sizeof(uint32_t) * nA);
        for (uint64_t i = 0; i < nA; i++) ix[i] = 0xffffffffu;
        uint32_t counter = 0, tsp = 0, nscc = 0, ncyc = 0;
        uint64_t incyc = 0;
        static K o2[MAXS];
        for (uint64_t r = 0; r < nA; r++) {
            if (ix[r] != 0xffffffffu) continue;
            uint32_t csp = 0;
            cs[csp] = (uint32_t)r; ce[csp] = 0; csp++;
            ix[r] = lo[r] = counter++; ts[tsp++] = (uint32_t)r; on[r] = 1;
            while (csp) {
                uint32_t v = cs[csp - 1];
                int n = succs(keys[slot[v]], o2, MAXS);
                /* successors inside F \ B, by index */
                uint32_t e = ce[csp - 1];
                int pushed = 0;
                while ((int)e < n) {
                    int64_t t = hget(o2[e]);
                    e++;
                    if (t < 0 || !idx[t]) continue;
                    uint32_t w = idx[t] - 1;
                    if (ix[w] == 0xffffffffu) {
                        ce[csp - 1] = e;
                        ix[w] = lo[w] = counter++; ts[tsp++] = w; on[w] = 1;
                        cs[csp] = w; ce[csp] = 0; csp++;
                        pushed = 1;
                        break;
                    } else if (on[w] && ix[w] < lo[v]) lo[v] = ix[w];
                }
                if (pushed) continue;
                ce[csp - 1] = e;
                csp--;
                if (csp && lo[v] < lo[cs[csp - 1]]) lo[cs[csp - 1]] = lo[v];
                if (lo[v] == ix[v]) {
                    uint32_t sz = 0, top = tsp;
                    while (1) { uint32_t w = ts[--tsp]; on[w] = 0; sz++; if (w == v) break; }
                    int cyc = sz > 1;
                    if (!cyc) {
                        int n3 = succs(keys[slot[v]], o2, MAXS);
                        for (int j = 0; j < n3; j++) if (o2[j] == keys[slot[v]]) cyc = 1;
                    }
                    nscc++;
                    if (cyc) {
                        ncyc++; incyc += sz;
                        if (ncyc <= 60) {
                            /* one cycle: walk inside the SCC from v until a repeat */
                            uint32_t *mem = malloc(sizeof(uint32_t) * sz);
                            for (uint32_t k2 = 0; k2 < sz; k2++) mem[k2] = ts[tsp + k2];
                            /* membership by sorting */
                            int cmp(const void *a, const void *b);
                            qsort(mem, sz, sizeof(uint32_t), cmp);
                            uint32_t *wk = malloc(sizeof(uint32_t) * (sz + 1)), L = 0, cur = v;
                            uint8_t *mk = calloc(nA, 1);
                            while (!mk[cur]) {
                                mk[cur] = 1; wk[L++] = cur;
                                int n3 = succs(keys[slot[cur]], o2, MAXS), mv = 0;
                                for (int j = 0; j < n3 && !mv; j++) {
                                    int64_t t = hget(o2[j]);
                                    if (t < 0 || !idx[t]) continue;
                                    uint32_t w = idx[t] - 1;
                                    if (bsearch(&w, mem, sz, sizeof(uint32_t), cmp)) { cur = w; mv = 1; }
                                }
                                if (!mv) break;
                            }
                            uint32_t s0 = 0;
                            while (s0 < L && wk[s0] != cur) s0++;
                            uint32_t clen = L - s0;
                            printf("SCC size %u, cycle length %u: ", sz, clen);
                            if (clen <= 3000) { for (uint32_t k2 = 0; k2 < clen; k2++) putchar('0' + row0(keys[slot[wk[s0 + k2]]])); }
                            else printf("(long)");
                            putchar('\n');
                            free(mem); free(wk); free(mk);
                        }
                    }
                    (void)top;
                }
            }
        }
        printf("COMP %u SCCs, %u with a cycle (%llu states in them)\n", nscc, ncyc, (unsigned long long)incyc);
    }
    printf("TIME %.1f s\n", now() - t0);
    return 0;
}

int cmp(const void *a, const void *b) {
    uint32_t x = *(const uint32_t *)a, y = *(const uint32_t *)b;
    return x < y ? -1 : x > y;
}
