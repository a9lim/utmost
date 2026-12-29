/* schain.c: tree-normal-form enumeration of the "S-chain" family.

   A machine with m states and k symbols is in the family if, started in
   state A on the first cell of a block 1^n (all else blank), it
     - halts, for n = 1;
     - halts or reaches S(1), for n = 2;
     - reaches S(u) before halting, for n >= 3, where u is one of
       T(n), T^2(n), ..., up to and including the first halving result
       of the orbit of n (T(v) = v/2 or (3v+1)/2).
   S(u) is "state A on the first cell of a block 1^u, all else blank"
   (anywhere on the tape). Since S(u) is again a start, the run from S(n)
   is a chain of such segments, and each segment is tested on its own.

   The tree: undefined entries are filled when a test first reads them,
   with every value (write, move, next state up to the first unused one,
   or halt); a branch dies when a test fails. Tests run for n = 1..N: the even n first, then 1, then the
   odd n by increasing M. A test fails when the head leaves a window of 4M + 40 cells
   around the block or the segment exceeds C1 M^2 + C2 steps (default 6, 200), M the
   largest orbit value in the segment.

   usage: schain m k N [blankstart [C1 C2 [seed]]]
     blankstart = 1: the start (and S) has the head on the blank left of
     the block instead of on its first cell.
   Prints every table that passes all N tests ("---" = never read).
   Env: OFFSET=c the value v is the block 1^(v + c) (default 0; a block
   of length 0 is the blank tape, which must halt); TESTS=2,4,... an
   explicit test list; MAXDEF=e prunes tables that would need more than e
   defined entries; SPLIT=d,P,p runs the p-th of
   P interleaved shares of the subtrees at d defined entries.     */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXQ 8
#define MAXS 8
#define W 8192
#define UNDEF (-1)
#define HALT (-2)

static int m, k, N, blankstart;
static int off;
static int maxdef = 99, ndef0;   /* MAXDEF: most entries a table may define */   /* OFFSET: the value v is the block 1^(v + off) */
static int tab[MAXQ][MAXS];          /* encoded w*2*MAXQ + d*MAXQ + q */
static unsigned char tape[W];
static long long nodes, found, failat[4096], faildepth[64];
static int depth;
static int splitd = -1, splitP = 1, splitp = 0;   /* SPLIT=d,P,p */
static long long splitc;
static long long C1 = 6, C2 = 200;
static int order[4096];   /* tests in order of increasing M */
static int allowed[4096][64], nallowed[4096], maxval[4096];

static long long T(long long v) { return v % 2 ? (3 * v + 1) / 2 : v / 2; }

static void prep(void) {
    for (int n = 1; n < 4096; n++) {
        long long v = n, M = n;
        nallowed[n] = 0;
        for (int j = 1; j < 64; j++) {
            int even = (v % 2 == 0);
            v = T(v);
            if (v > M) M = v;
            allowed[n][nallowed[n]++] = (int)v;
            if (even) break;
        }
        maxval[n] = (int)M;
    }
    /* order: even n increasing (the halving tests), then n = 1, then odd
       n by increasing M */
    int c = 0;
    for (int n = 2; n <= N; n += 2) order[c++] = n;
    order[c++] = 1;
    int c0 = c;
    for (int n = 3; n <= N; n += 2) order[c++] = n;
    for (int i = c0; i < N; i++)          /* stable sort by M */
        for (int j = i + 1; j < N; j++)
            if (maxval[order[j]] < maxval[order[i]] ||
                (maxval[order[j]] == maxval[order[i]] && order[j] < order[i])) {
                int t = order[i]; order[i] = order[j]; order[j] = t;
            }
}

enum { R_OK, R_FAIL, R_BRANCH };
static int bq, bs;

/* run test n; returns R_OK, R_FAIL, or R_BRANCH with (bq, bs) */
static int test(int n) {
    int M = maxval[n];
    if (4 * M + 40 >= W / 2) return R_FAIL;
    int o = W / 2;
    int lo = o - 4 * M - 40, hi = o + 4 * M + 40;
    memset(tape + lo - 2, 0, hi - lo + 4);
    int b = n + off;       /* block length */
    if (b < 0) return R_OK;
    for (int i = 0; i < b; i++) tape[o + i] = 1;
    int pos = blankstart ? o - 1 : o, q = 0;
    int ones = b;          /* number of nonzero cells */
    long long budget = C1 * (long long)M * M + C2;
    for (long long t = 0; t < budget; t++) {
        int s = tape[pos];
        int e = tab[q][s];
        if (e == UNDEF) { bq = q; bs = s; return R_BRANCH; }
        if (e == HALT) {
            if (n == 1 || n == 2) return R_OK;
            return R_FAIL;
        }
        int w = e / (2 * MAXQ), d = (e / MAXQ) % 2, nq = e % MAXQ;
        if (s == 0 && w != 0) ones++;
        else if (s != 0 && w == 0) ones--;
        tape[pos] = (unsigned char)w;
        pos += d ? 1 : -1;
        q = nq;
        if (pos <= lo || pos >= hi) return R_FAIL;
        if (q == 0) {
            int p = blankstart ? pos + 1 : pos;
            if (tape[p] == 1 && tape[p - 1] == 0 && (!blankstart || 1) &&
                tape[p + ones] == 0 && tape[p + ones - 1] == 1) {
                int j = 0;
                while (tape[p + j] == 1) j++;
                if (j == ones) {
                    if (n == 1) return R_FAIL;
                    for (int a = 0; a < nallowed[n]; a++)
                        if (allowed[n][a] + off == j) return R_OK;
                    return R_FAIL;
                }
            }
        }
    }
    return R_FAIL;
}

static void print_table(void) {
    for (int q = 0; q < m; q++) {
        if (q) putchar('_');
        for (int s = 0; s < k; s++) {
            int e = tab[q][s];
            if (e == UNDEF) printf("---");
            else if (e == HALT) printf("1RZ");
            else printf("%d%c%c", e / (2 * MAXQ), (e / MAXQ) % 2 ? 'R' : 'L', 'A' + e % MAXQ);
        }
    }
    putchar('\n');
    fflush(stdout);
}

/* states used = 1 + max next state seen; symbols used = max written */
static void dfs(int ti, int qused, int sused) {
    nodes++;
    if ((nodes & ((1 << 24) - 1)) == 0) {
        fprintf(stderr, "nodes=%lld found=%lld at ", nodes, found);
        for (int q = 0; q < m; q++) for (int s2 = 0; s2 < k; s2++) {
            int e = tab[q][s2];
            if (e == UNDEF) fprintf(stderr, "---");
            else if (e == HALT) fprintf(stderr, "1RZ");
            else fprintf(stderr, "%d%c%c", e / (2 * MAXQ), (e / MAXQ) % 2 ? 'R' : 'L', 'A' + e % MAXQ);
        }
        fprintf(stderr, "\n");
    }
    for (;;) {
        if (ti > N) { found++; print_table(); return; }
        int r = test(order[ti - 1]);
        if (r == R_FAIL) { failat[ti]++; faildepth[depth]++; return; }
        if (r == R_OK) { ti++; continue; }
        break;
    }
    int q = bq, s = bs;
    if (ndef0 + depth >= maxdef) { faildepth[depth]++; return; }
    depth++;
#define SKIP() (depth == splitd && (splitc++ % splitP) != splitp)
    /* halt */
    tab[q][s] = HALT;
    if (!SKIP()) dfs(ti, qused, sused);
    int qmax = qused < m ? qused : m - 1;   /* may introduce state qused */
    int smax = sused + 1 < k ? sused + 1 : k - 1;
    for (int w = 0; w <= smax; w++)
        for (int d = 0; d < 2; d++)
            for (int nq = 0; nq <= qmax; nq++) {
                tab[q][s] = w * 2 * MAXQ + d * MAXQ + nq;
                if (SKIP()) continue;
                dfs(ti, nq + 1 > qused ? nq + 1 : qused, w > sused ? w : sused);
            }
    tab[q][s] = UNDEF;
    depth--;
}

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: schain m k N [blankstart] [C1 C2]\n"); return 1; }
    m = atoi(argv[1]); k = atoi(argv[2]); N = atoi(argv[3]);
    blankstart = argc > 4 ? atoi(argv[4]) : 0;
    if (argc > 6) { C1 = atoll(argv[5]); C2 = atoll(argv[6]); }
    prep();
    if (getenv("OFFSET")) off = atoi(getenv("OFFSET"));
    if (getenv("SPLIT")) sscanf(getenv("SPLIT"), "%d,%d,%d", &splitd, &splitP, &splitp);
    if (getenv("TESTS")) {   /* explicit test list, e.g. TESTS=2,4,6,1,3 */
        int c = 0;
        for (char *p = getenv("TESTS"); *p; ) {
            order[c++] = (int)strtol(p, &p, 10);
            if (*p == ',') p++;
        }
        N = c;
    }
    for (int q = 0; q < MAXQ; q++) for (int s = 0; s < MAXS; s++) tab[q][s] = UNDEF;
    int qused = 1, sused = 1;
    if (argc > 7) {      /* seed: a table string, "---" entries left free */
        const char *sp = argv[7];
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
    if (getenv("MAXDEF")) maxdef = atoi(getenv("MAXDEF"));
    for (int q = 0; q < m; q++) for (int s = 0; s < k; s++) if (tab[q][s] != UNDEF) ndef0++;
    dfs(1, qused, sused);
    fprintf(stderr, "m=%d k=%d N=%d blankstart=%d nodes=%lld found=%lld\n", m, k, N, blankstart, nodes, found);
    fprintf(stderr, "fails by test (n):");
    for (int i = 1; i <= N; i++) if (failat[i]) fprintf(stderr, " %d:%lld", order[i - 1], failat[i]);
    fprintf(stderr, "\nfails by entries defined:");
    for (int i = 0; i < 64; i++) if (faildepth[i]) fprintf(stderr, " %d:%lld", i, faildepth[i]);
    fprintf(stderr, "\n");
    return 0;
}
