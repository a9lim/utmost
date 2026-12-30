/* tern2.c: seeded search for two-state ternary 3x+1 machines.

   The halving is fixed: state A = remainder 0, B = remainder 1, sweeping
   right over the input digits P[0..2] and writing the outputs Q[0..2]:
     A on P[d] -> Q[d/2],       R, (d odd ? B : A)
     B on P[d] -> Q[(3+d)/2],   R, ((1+d) odd ? B : A)
   Every other entry is free (any write, move, next state, or halt).

   R_n starts in A on a tape holding V = n + c in ternary, MSD left, with
   digit d as P[d] (V = 0: no digits), an optional prefix symbol left of the
   digits and an optional suffix symbol right of them; the head on the first
   cell (prefix, else MSD) or one cell left of it.

   Test (as collatz-symbols/merge.c): R_1 and R_2 halt; every other tested
   n reaches a configuration that R_{T(n)} or R_{T^2(n)} had before that run
   merged (or halted). Configurations are compared up to translation and up
   to leading P[0] cells left of the head (leading zeros may pile up), and
   are sampled only when the head stands at or left of the first cell that
   is not blank and not a leading P[0] (round starts are such times).

   usage: tern2 k case c prefix suffix headshift Mmax [C1 C2 [seed]]
     seed: a standard-format table whose non-"---" entries are fixed too
   NEAR=i prints "near n table" for each table that fails at test index i
   or later.
     k       symbols (6 or 7)
     case    0: blank = P[0]  (P = 0 1 2, Q = 3 4 5)
             1: blank = Q[0]  (P = 1 2 3, Q = 0 4 5)
             2: blank = Q[1]  (P = 1 2 3, Q = 4 0 5)
             3: blank = Q[2]  (P = 1 2 3, Q = 4 5 0)
             4: blank apart   (P = 1 2 3, Q = 4 5 6), k = 7 only
     prefix, suffix: a symbol, or -1 for none
   Prints every table that passes; "---" = never read.                     */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define W 2048
#define UNDEF (-1)
#define HALT (-2)
#define MAXT 256
#define HB 14
#define HS (1 << HB)

typedef unsigned long long u64;
static int k, cas, coff, pre, suf, hsh, Mmax;
static long long C1 = 30, C2 = 400;
static int P[3], Q[3];
static int tab[2][8];
static unsigned char tape[W];
static long long nodes, found, failat[100000];
static int ntests, order[MAXT], idx_of[100000];
static int tau[MAXT];
static long long Tv[100000];

typedef struct { u64 key; int t; unsigned gen; } slot;
static slot *ht[MAXT];
static unsigned gen[MAXT], gcount = 1;

static long long T(long long v) { return v % 2 ? (3 * v + 1) / 2 : v / 2; }
static void ht_insert(int i, u64 key, int t) {
    slot *h = ht[i]; unsigned g = gen[i];
    u64 s = (key * 0x9E3779B97F4A7C15ULL) >> (64 - HB);
    for (;;) {
        if (h[s].gen != g) { h[s].gen = g; h[s].key = key; h[s].t = t; return; }
        if (h[s].key == key) return;
        s = (s + 1) & (HS - 1);
    }
}
static int ht_find(int i, u64 key) {
    slot *h = ht[i]; unsigned g = gen[i];
    if (!g) return -1;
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
static int ndig(long long v) { int L = 0; while (v) { L++; v /= 3; } return L; }

static void prep(void) {
    int c = 0;
    static long long Ms[100000];
    for (int n = 1; n <= Mmax && c < MAXT; n++) {
        long long M = maxorb(n);
        if (M <= Mmax || n <= 2) { order[c++] = n; Ms[n] = M; }
    }
    for (int i = 0; i < c; i++)
        for (int j = i + 1; j < c; j++) {
            int a = order[i], b = order[j];
            int ka = a > 2, kb = b > 2, sw = 0;
            if (kb < ka) sw = 1;
            else if (kb == ka) sw = ka ? (Ms[b] < Ms[a] || (Ms[b] == Ms[a] && depth1(b) < depth1(a))) : b < a;
            if (sw) { order[i] = b; order[j] = a; }
        }
    ntests = c;
    for (int i = 0; i < c; i++) idx_of[order[i]] = i;
    for (int n = 1; n <= Mmax; n++) Tv[n] = T(n);
    for (int i = 0; i < c; i++) ht[i] = calloc(HS, sizeof(slot));
}

/* canonical key, or 0 if the head is not at the left end. Leading P[0]
   digits (those left of the first other digit, not under the head) are
   dropped; other cells, markers included, are kept. Sampled only when the
   head is at or left of the first digit that is not a dropped zero.     */
static int isdig[8];
static u64 ckey(int lo, int hi, int pos, int q) {
    int a = lo, e = hi;
    while (a <= hi && tape[a] == 0) a++;
    if (a > hi) return 0x1234567ULL * (q + 1);            /* blank tape */
    while (e > a && tape[e] == 0) e--;
    if (pos < a) a = pos;
    if (pos > e) e = pos;
    u64 h = 1469598103934665603ULL;
    int lead = 1, hidx = -1, idx = 0, firstsig = -1;
    for (int i = a; i <= e; i++) {
        int s = tape[i];
        if (lead && isdig[s] && s != P[0]) { lead = 0; firstsig = i; }
        if (lead && s == P[0] && P[0] != 0 && i != pos) continue;
        if (i == pos) hidx = idx;
        h = (h ^ (u64)(s + 1)) * 1099511628211ULL;
        idx++;
    }
    if (firstsig >= 0 && pos > firstsig) return 0;
    h = (h ^ (u64)(hidx + 7) * 0x9E3779B97F4A7C15ULL) * 1099511628211ULL;
    return (h << 1 | (u64)q) | 1ULL << 63;
}

enum { R_OK, R_FAIL, R_BRANCH };
static int bq, bs;

static int test(int ti) {
    int n = order[ti];
    int base = n <= 2;
    long long V = n + coff;
    if (V < 0) return R_FAIL;
    long long U = base ? 2 : (n > Tv[n] ? n : Tv[n]);
    int L = ndig(U + (coff > 0 ? coff : 0)) + 3;
    long long budget = C1 * L * L + C2;
    int reach = 3 * L + 30;
    int o = W / 2, lo = o - reach, hi = o + reach;
    memset(tape + lo - 1, 0, hi - lo + 2);
    int p = o;
    if (pre >= 0) tape[p++] = (unsigned char)pre;
    int d[40], nd = 0;
    for (long long v = V; v; v /= 3) d[nd++] = (int)(v % 3);
    for (int i = nd - 1; i >= 0; i--) tape[p++] = (unsigned char)P[d[i]];
    if (suf >= 0) tape[p++] = (unsigned char)suf;
    int pos = o + hsh, q = 0;
    gen[ti] = ++gcount;
    int tg[2], nt = 0;
    if (!base) {
        long long u = n;
        for (int j = 1; j <= 2; j++) {
            u = T(u);
            if (u > Mmax) break;
            tg[nt++] = idx_of[u];
            if (u <= 2) break;
        }
    }
    int curlo = lo, curhi = hi;
    for (long long t = 0; t < budget; t++) {
        u64 key = ckey(curlo, curhi, pos, q);
        if (key) {
            if (!base)
                for (int a = 0; a < nt; a++) {
                    int s = ht_find(tg[a], key);
                    if (s >= 0 && s < tau[tg[a]]) { tau[ti] = (int)t; return R_OK; }
                }
            ht_insert(ti, key, (int)t);
        }
        int sym = tape[pos];
        int en = tab[q][sym];
        if (en == UNDEF) { bq = q; bs = sym; return R_BRANCH; }
        if (en == HALT) {
            if (base) { tau[ti] = (int)t + 1; return R_OK; }
            return R_FAIL;
        }
        int w = en / 4, dr = (en / 2) % 2, nq = en % 2;
        tape[pos] = (unsigned char)w;
        pos += dr ? 1 : -1;
        q = nq;
        if (pos <= lo || pos >= hi) return R_FAIL;
    }
    return R_FAIL;
}

static void print_table(FILE *f) {
    for (int q = 0; q < 2; q++) {
        if (q) fputc('_', f);
        for (int s = 0; s < k; s++) {
            int en = tab[q][s];
            if (en == UNDEF) fprintf(f, "---");
            else if (en == HALT) fprintf(f, "1RZ");
            else fprintf(f, "%d%c%c", en / 4, (en / 2) % 2 ? 'R' : 'L', 'A' + en % 2);
        }
    }
    fputc('\n', f); fflush(f);
}

static int nearidx = -1;
static void dfs(int ti) {
    nodes++;
    for (;;) {
        if (ti >= ntests) { found++; print_table(stdout); return; }
        int r = test(ti);
        if (r == R_FAIL) {
            failat[order[ti]]++;
            if (nearidx >= 0 && ti >= nearidx) { printf("near %d ", order[ti]); print_table(stdout); }
            return;
        }
        if (r == R_OK) { ti++; continue; }
        break;
    }
    int q = bq, s = bs;
    tab[q][s] = HALT;
    dfs(ti);
    for (int w = 0; w < k; w++)
        for (int dr = 0; dr < 2; dr++)
            for (int nq = 0; nq < 2; nq++) { tab[q][s] = w * 4 + dr * 2 + nq; dfs(ti); }
    tab[q][s] = UNDEF;
}

int main(int argc, char **argv) {
    if (argc < 8) { fprintf(stderr, "usage: tern2 k case c prefix suffix headshift Mmax [C1 C2 [seed]]\n"); return 1; }
    k = atoi(argv[1]); cas = atoi(argv[2]); coff = atoi(argv[3]);
    pre = atoi(argv[4]); suf = atoi(argv[5]); hsh = atoi(argv[6]); Mmax = atoi(argv[7]);
    if (argc > 9) { C1 = atoll(argv[8]); C2 = atoll(argv[9]); }
    int Ps[5][3] = {{0,1,2},{1,2,3},{1,2,3},{1,2,3},{1,2,3}};
    int Qs[5][3] = {{3,4,5},{0,4,5},{4,0,5},{4,5,0},{4,5,6}};
    memcpy(P, Ps[cas], sizeof P); memcpy(Q, Qs[cas], sizeof Q);
    for (int i = 0; i < 3; i++) { isdig[P[i]] = 1; isdig[Q[i]] = 1; }
    if (cas == 4 && k < 7) { fprintf(stderr, "case 4 needs k = 7\n"); return 1; }
    if (getenv("NEAR")) nearidx = atoi(getenv("NEAR"));
    prep();
    for (int q = 0; q < 2; q++) for (int s = 0; s < 8; s++) tab[q][s] = UNDEF;
    for (int dd = 0; dd < 3; dd++) {
        tab[0][P[dd]] = Q[dd / 2] * 4 + 1 * 2 + (dd % 2);
        tab[1][P[dd]] = Q[(3 + dd) / 2] * 4 + 1 * 2 + ((1 + dd) % 2);
    }
    if (argc > 10) {
        const char *sp = argv[10];
        for (int q = 0; q < 2; q++) {
            for (int s = 0; s < k; s++, sp += 3) {
                if (sp[0] == '-') continue;
                if (sp[2] == 'Z') { tab[q][s] = HALT; continue; }
                tab[q][s] = (sp[0] - '0') * 4 + (sp[1] == 'R') * 2 + (sp[2] - 'A');
            }
            if (*sp == '_') sp++;
        }
    }
    dfs(0);
    fprintf(stderr, "k=%d case=%d c=%d pre=%d suf=%d hs=%d tests=%d nodes=%lld found=%lld fails:",
            k, cas, coff, pre, suf, hsh, ntests, nodes, found);
    for (int i = 0; i < ntests; i++) if (failat[order[i]]) fprintf(stderr, " %d:%lld", order[i], failat[order[i]]);
    fprintf(stderr, "\n");
    return 0;
}
