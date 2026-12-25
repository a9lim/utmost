/* Plain simulator for (m,2) machines in the repo's conventions.
 *
 *   sim SPEC CONFIG MAXSTEPS [MODE] [LIMIT]
 *
 * SPEC    rows A,B,.. joined by '_', cells "wDq" or "---" (halt: one step,
 *         tape unchanged).
 * CONFIG  e.g. "B:1010[0]1"
 * MODE    0  final line only (default)
 *         1  print the configuration each time the head changes direction
 *         2  print it each time the head steps outside the hull visited so far
 *         3  print every step
 * LIMIT   stop printing after this many lines (default 200); the run goes on.
 *
 * The final line is  "halt T" or "running T", then the span of the non-blank
 * hull and the configuration (run-length coded when long).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define N (1L << 27)
static unsigned char *tape;
static int W[8][2], D[8][2], Q[8][2], H[8][2];
static long lo, hi; /* hull of non-blank cells and the head, inclusive */

static void show(int q, long pos, long long t) {
    long a = lo < pos ? lo : pos, b = hi > pos ? hi : pos;
    while (a < pos && !tape[a]) a++;
    while (b > pos && !tape[b]) b--;
    printf("%12lld  %c:", t, 'A' + q);
    if (b - a < 160) {
        for (long i = a; i <= b; i++) {
            if (i == pos) printf("[%d]", tape[i]);
            else putchar('0' + tape[i]);
        }
    } else {
        long i = a;
        while (i <= b) {
            if (i == pos) { printf(" [%d] ", tape[i]); i++; continue; }
            long j = i;
            while (j <= b && j != pos && tape[j] == tape[i]) j++;
            if (j - i > 3) printf("%d^%ld ", tape[i], j - i);
            else for (long k = i; k < j; k++) putchar('0' + tape[k]);
            i = j;
        }
    }
    printf("   (span %ld)\n", b - a + 1);
}

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: sim SPEC CONFIG MAXSTEPS [MODE] [LIMIT]\n"); return 2; }
    const char *spec = argv[1];
    int m = 0;
    for (const char *p = spec; *p; m++) {
        for (int s = 0; s < 2; s++) {
            if (p[0] == '-' || p[2] == 'Z') H[m][s] = 1;
            else { W[m][s] = p[0] - '0'; D[m][s] = p[1] == 'L' ? -1 : 1; Q[m][s] = p[2] - 'A'; }
            p += 3;
        }
        if (*p == '_') p++;
    }
    tape = calloc(N, 1);
    long pos = N / 2, c = N / 2;
    int q = argv[2][0] - 'A';
    int seen = 0;
    lo = hi = pos;
    for (const char *p = argv[2] + 2; *p; p++) {
        if (*p == '[') { pos = c; seen = 1; continue; }
        if (*p == ']') continue;
        tape[c++] = *p - '0';
    }
    if (!seen) { fprintf(stderr, "no head in config\n"); return 2; }
    lo = N / 2; hi = c - 1;
    if (pos < lo) lo = pos;
    if (pos > hi) hi = pos;
    long long max = atoll(argv[3]), t = 0;
    int mode = argc > 4 ? atoi(argv[4]) : 0;
    long limit = argc > 5 ? atol(argv[5]) : 200, lines = 0;
    int lastd = 0, halted = 0;
    long vlo = pos, vhi = pos;
    if (mode) show(q, pos, 0);
    while (t < max) {
        int s = tape[pos];
        if (H[q][s]) { halted = 1; t++; break; }
        int d = D[q][s];
        if (mode == 1 && lastd && d != lastd && lines < limit) { show(q, pos, t); lines++; }
        tape[pos] = W[q][s];
        q = Q[q][s];
        pos += d;
        lastd = d;
        t++;
        if (pos < lo) lo = pos;
        if (pos > hi) hi = pos;
        if (pos < 8 || pos > N - 8) { fprintf(stderr, "tape exhausted at %lld\n", t); break; }
        if (mode == 2 && (pos < vlo || pos > vhi) && lines < limit) { show(q, pos, t); lines++; }
        if (pos < vlo) vlo = pos;
        if (pos > vhi) vhi = pos;
        if (mode == 3 && lines < limit) { show(q, pos, t); lines++; }
    }
    printf("%s ", halted ? "halt" : "running");
    show(q, pos, t);
    return 0;
}
