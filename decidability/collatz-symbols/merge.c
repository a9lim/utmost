/* merge.c: tree-normal-form enumeration of the "merge" family.

   R_n is the run from S(n): state A, a block of n - e ones from the origin,
   all else blank, the head on the first cell of the block (or, with
   blankstart, on the blank left of it). A machine is in the family if
     - R_1 and R_2 halt, and
     - for every other tested n, R_n reaches a configuration (equal up to
       translation) that R_u has at a time before tau(u), for u = T(n) or
       u = T^2(n) (T^j for j <= J), with T(v) = v/2 or (3v+1)/2. tau(u) is
       the time at which R_u itself merged (or halted, for u = 1, 2).
   So R_n halts iff R_{T(n)} halts, and each merge is a real step forward:
   R_n meets R_{T(n)} before R_{T(n)} has moved on to T^2(n). The family
   contains Madison's (7, 2), (4, 3), (3, 4) and (2, 7) and the S-chain
   family of collatz-below/schain.c.

   Configurations are compared by a polynomial hash over absolute cells,
   normalised by the head position (mod 2^61 - 1), with the state.

   Tests: every n with max orbit value M(n) <= Mmax, ordered by M(n) and
   then by distance to 1, so each T(n) is run before n. Budget of a test:
   C1 V^2 + C2 steps, V = max(n, T(n)) (V = 8 for the base runs); the head
   must stay within 4V + 40 cells of the block.

   usage: merge m k Mmax [blankstart [e [J [C1 C2 [seed]]]]]
   HALTK=K makes every n <= K a base run (it only has to halt, by any
   route; "reaches 1" is "enters {1..K}" since every v <= K reaches 1),
   with budget C1 M^2 (depth + 1) + C2 from its orbit max M, capped at
   40000 steps.
   NEAR=i prints, as "near n table", each partial table that fails only at
   test index i or later.
   ENDSYM=s in the environment puts symbol s right after the block (a
   terminator; the seed should then use s).
   SPLIT=d,p,r in the environment explores only the subtrees at branch
   depth d whose index is r mod p (for running p processes).
   Prints every table that passes all tests ("---" = never read).        */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define MAXQ 8
#define MAXS 8
#define W 4096
#define UNDEF (-1)
#define HALT (-2)
#define MAXT 512
#define HB 16
#define HS (1 << HB)

typedef unsigned long long u64;
static const u64 P = (1ULL << 61) - 1;
static u64 mulmod(u64 a, u64 b) {
    unsigned __int128 z = (unsigned __int128)a * b;
    u64 lo = (u64)(z & P), hi = (u64)(z >> 61);
    u64 r = lo + hi;
    if (r >= P) r -= P;
    return r;
}
static u64 xp[W], ixp[W];

static int m, k, Mmax, blankstart, e_off, J = 2, term = 0, haltk = 2;
static int tab[MAXQ][MAXS];
static unsigned char tape[W];
static long long nodes, found, failat[MAXT];
static long long C1 = 6, C2 = 200;
static int ntests, order[MAXT], idx_of[100000], dep[100000];
static long long Morb[100000];
static long long Tv[100000];
static int tau[MAXT];

/* per-test hash tables with generation stamps */
typedef struct { u64 key; int t; unsigned gen; } slot;
static slot *ht[MAXT];
static unsigned gen[MAXT], gcount = 1;

static long long T(long long v) { return v % 2 ? (3 * v + 1) / 2 : v / 2; }

static void ht_insert(int i, u64 key, int t) {
    slot *h = ht[i];
    unsigned g = gen[i];
    u64 s = (key * 0x9E3779B97F4A7C15ULL) >> (64 - HB);
    for (;;) {
        if (h[s].gen != g) { h[s].gen = g; h[s].key = key; h[s].t = t; return; }
        if (h[s].key == key) return;      /* keep first time */
        s = (s + 1) & (HS - 1);
    }
}
static int ht_find(int i, u64 key) {
    slot *h = ht[i];
    unsigned g = gen[i];
    u64 s = (key * 0x9E3779B97F4A7C15ULL) >> (64 - HB);
    for (;;) {
        if (h[s].gen != g) return -1;
        if (h[s].key == key) return h[s].t;
        s = (s + 1) & (HS - 1);
    }
}

static long long maxorb(long long n) {
    long long M = n;
    while (n != 1) { n = T(n); if (n > M) M = n; if (M > 1000000) break; }
    return M;
}
static int depth1(long long n) { int d = 0; while (n != 1) { n = T(n); d++; } return d; }

static void prep(void) {
    int c = 0;
    static long long Ms[100000]; static int ds[100000];
    for (int n = 1; n <= Mmax; n++) {
        long long M = maxorb(n);
        if (M <= Mmax || n <= haltk) { order[c++] = n; Ms[n] = M; ds[n] = depth1(n); }
        Morb[n] = M; dep[n] = depth1(n);
    }
    /* sort: base runs (n <= haltk) first; then by (M, depth) */
    for (int i = 0; i < c; i++)
        for (int j = i + 1; j < c; j++) {
            int a = order[i], b = order[j];
            int ka = a <= haltk ? 0 : 1, kb = b <= haltk ? 0 : 1;
            int swap = 0;
            if (kb < ka) swap = 1;
            else if (kb == ka) {
                if (ka == 0) swap = b < a;
                else if (Ms[b] < Ms[a] || (Ms[b] == Ms[a] && ds[b] < ds[a])) swap = 1;
            }
            if (swap) { order[i] = b; order[j] = a; }
        }
    ntests = c;
    for (int i = 0; i < c; i++) idx_of[order[i]] = i;
    for (int n = 1; n <= Mmax; n++) Tv[n] = T(n);
    for (int i = 0; i < c; i++) ht[i] = calloc(HS, sizeof(slot));
    u64 x = 1469598103934665603ULL % P, ix;
    /* inverse of x by Fermat */
    { u64 r = 1, b = x, ex = P - 2; while (ex) { if (ex & 1) r = mulmod(r, b); b = mulmod(b, b); ex >>= 1; } ix = r; }
    xp[0] = ixp[0] = 1;
    for (int i = 1; i < W; i++) { xp[i] = mulmod(xp[i - 1], x); ixp[i] = mulmod(ixp[i - 1], ix); }
}

enum { R_OK, R_FAIL, R_BRANCH };
static int bq, bs;

static int test(int ti) {
    int n = order[ti];
    int base = n <= haltk;
    long long V = base ? 8 : (n > Tv[n] ? n : Tv[n]);
    long long budget = C1 * V * V + C2;
    int reach = 4 * (int)V + 40;
    if (base && n > 2) {
        /* the slack: n <= haltk only has to halt, by any route */
        long long Vb = Morb[n] > 8 ? Morb[n] : 8;
        budget = C1 * Vb * Vb * (dep[n] + 1) + C2;
        if (budget > 40000) budget = 40000;
        reach = 4 * (int)Vb * (dep[n] + 1) + 40;
        if (reach > W / 2 - 4) reach = W / 2 - 4;
    }
    int o = W / 2;
    int lo = o - reach, hi = o + reach;
    if (lo < 2 || hi > W - 2) return R_FAIL;
    memset(tape + lo - 1, 0, hi - lo + 2);
    u64 H = 0;
    for (int i = 0; i < n - e_off; i++) { tape[o + i] = 1; H = (H + xp[o + i]) % P; }
    if (term) { int tp = o + (n - e_off > 0 ? n - e_off : 0); tape[tp] = (unsigned char)term; H = (H + mulmod(xp[tp], (u64)term)) % P; }
    int pos = blankstart ? o - 1 : o, q = 0;
    gen[ti] = ++gcount;
    /* targets */
    int tg[4], nt = 0;
    if (!base) {
        long long u = n;
        for (int j = 1; j <= J; j++) {
            u = T(u);
            if (u > Mmax) break;
            tg[nt++] = idx_of[u];
            if (u == 1) break;
        }
    }
    for (long long t = 0; t < budget; t++) {
        u64 key = (mulmod(H, ixp[pos]) << 3) | (u64)q;
        if (!base)
            for (int a = 0; a < nt; a++) {
                int s = ht_find(tg[a], key);
                if (s >= 0 && s < tau[tg[a]]) { tau[ti] = (int)t; return R_OK; }
            }
        ht_insert(ti, key, (int)t);
        int sym = tape[pos];
        int en = tab[q][sym];
        if (en == UNDEF) { bq = q; bs = sym; return R_BRANCH; }
        if (en == HALT) {
            if (base) { tau[ti] = (int)t + 1; return R_OK; }
            return R_FAIL;
        }
        int w = en / (2 * MAXQ), d = (en / MAXQ) % 2, nq = en % MAXQ;
        if (w != sym) {
            u64 dlt = mulmod(xp[pos], (u64)(w > sym ? w - sym : sym - w));
            H = w > sym ? (H + dlt) % P : (H + P - dlt) % P;
        }
        tape[pos] = (unsigned char)w;
        pos += d ? 1 : -1;
        q = nq;
        if (pos <= lo || pos >= hi) return R_FAIL;
    }
    return R_FAIL;
}

static void print_table(FILE *f) {
    for (int q = 0; q < m; q++) {
        if (q) fputc('_', f);
        for (int s = 0; s < k; s++) {
            int en = tab[q][s];
            if (en == UNDEF) fprintf(f, "---");
            else if (en == HALT) fprintf(f, "1RZ");
            else fprintf(f, "%d%c%c", en / (2 * MAXQ), (en / MAXQ) % 2 ? 'R' : 'L', 'A' + en % MAXQ);
        }
    }
    fputc('\n', f);
    fflush(f);
}

static int nearidx = -1;
static int depth, splitd = -1, splitp = 1, splitr = 0;
static long long splitc;

static void dfs(int ti, int qused, int sused) {
    if (depth == splitd && (splitc++ % splitp) != splitr) return;
    nodes++;
    if ((nodes & ((1 << 24) - 1)) == 0) {
        fprintf(stderr, "nodes=%lld found=%lld at ", nodes, found);
        print_table(stderr);
    }
    for (;;) {
        if (ti >= ntests) { found++; print_table(stdout); return; }
        int r = test(ti);
        if (r == R_FAIL) {
            failat[ti]++;
            if (nearidx >= 0 && ti >= nearidx) { fprintf(stdout, "near %d ", order[ti]); print_table(stdout); }
            return;
        }
        if (r == R_OK) { ti++; continue; }
        break;
    }
    int q = bq, s = bs;
    depth++;
    tab[q][s] = HALT;
    dfs(ti, qused, sused);
    int qmax = qused < m ? qused : m - 1;
    int smax = sused + 1 < k ? sused + 1 : k - 1;
    for (int w = 0; w <= smax; w++)
        for (int d = 0; d < 2; d++)
            for (int nq = 0; nq <= qmax; nq++) {
                tab[q][s] = w * 2 * MAXQ + d * MAXQ + nq;
                dfs(ti, nq + 1 > qused ? nq + 1 : qused, w > sused ? w : sused);
            }
    tab[q][s] = UNDEF;
    depth--;
}

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: merge m k Mmax [blankstart [e [J [C1 C2 [seed]]]]]\n"); return 1; }
    m = atoi(argv[1]); k = atoi(argv[2]); Mmax = atoi(argv[3]);
    blankstart = argc > 4 ? atoi(argv[4]) : 0;
    e_off = argc > 5 ? atoi(argv[5]) : 0;
    J = argc > 6 ? atoi(argv[6]) : 2;
    if (argc > 8) { C1 = atoll(argv[7]); C2 = atoll(argv[8]); }
    if (getenv("HALTK")) haltk = atoi(getenv("HALTK"));
    if (getenv("NEAR")) nearidx = atoi(getenv("NEAR"));
    if (getenv("ENDSYM")) term = atoi(getenv("ENDSYM"));
    if (getenv("SPLIT")) sscanf(getenv("SPLIT"), "%d,%d,%d", &splitd, &splitp, &splitr);
    prep();
    for (int q = 0; q < MAXQ; q++) for (int s = 0; s < MAXS; s++) tab[q][s] = UNDEF;
    int qused = 1, sused = 1;
    if (argc > 9) {
        const char *sp = argv[9];
        if ((int)strlen(sp) != m * 3 * k + (m - 1)) {
            fprintf(stderr, "seed %s: want %d rows of %d characters\n", sp, m, 3 * k);
            return 1;
        }
        for (int q = 0; q < m; q++) {
            for (int s = 0; s < k; s++, sp += 3) {
                if (sp[0] == '-') continue;
                if (sp[2] == 'Z') { tab[q][s] = HALT; continue; }
                int w = sp[0] - '0', d = sp[1] == 'R', nq = sp[2] - 'A';
                tab[q][s] = w * 2 * MAXQ + d * MAXQ + nq;
                if (nq + 1 > qused) qused = nq + 1;
                if (w > sused) sused = w;
            }
            if (*sp == '_') sp++;
        }
    }
    fprintf(stderr, "tests (%d):", ntests);
    for (int i = 0; i < ntests; i++) fprintf(stderr, " %d", order[i]);
    fprintf(stderr, "\n");
    dfs(0, qused, sused);
    fprintf(stderr, "m=%d k=%d Mmax=%d blankstart=%d e=%d J=%d nodes=%lld found=%lld\n",
            m, k, Mmax, blankstart, e_off, J, nodes, found);
    fprintf(stderr, "fails by test (n):");
    for (int i = 0; i < ntests; i++) if (failat[i]) fprintf(stderr, " %d:%lld", order[i], failat[i]);
    fprintf(stderr, "\n");
    return 0;
}
