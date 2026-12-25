/* Batch runner:  brute SPEC [span] < lines
 * Each input line:  "<state index> <head offset> <cells> <cap>"  where cells is
 * the written part of the tape, e.g. "2 3 1101001 100000".  Output per line:
 * the halting step count, or -1 if the cap was reached; with a second
 * argument, also the number of cells the run touched (start tape included).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define N (1L << 22)
static unsigned char tape[N];
static int W[8][2], D[8][2], Q[8][2], H[8][2];

int main(int argc, char **argv) {
    if (argc < 2) return 2;
    const char *p = argv[1];
    for (int m = 0; *p; m++) {
        for (int s = 0; s < 2; s++) {
            if (p[0] == '-' || p[2] == 'Z') H[m][s] = 1;
            else { W[m][s] = p[0] - '0'; D[m][s] = p[1] == 'L' ? -1 : 1; Q[m][s] = p[2] - 'A'; }
            p += 3;
        }
        if (*p == '_') p++;
    }
    int q, h;
    long long cap;
    static char cells[1 << 16];
    while (scanf("%d %d %65535s %lld", &q, &h, cells, &cap) == 4) {
        long n = strlen(cells), base = N / 2, lo, hi;
        for (long i = 0; i < n; i++) tape[base + i] = cells[i] - '0';
        long pos = base + h;
        lo = base; hi = base + n - 1;
        long long t = 0, res = -1;
        while (t < cap) {
            int s = tape[pos];
            if (H[q][s]) { res = t + 1; break; }
            tape[pos] = W[q][s];
            pos += D[q][s];
            q = Q[q][s];
            t++;
            if (pos < lo) lo = pos;
            if (pos > hi) hi = pos;
            if (pos < 4 || pos > N - 4) break;
        }
        if (argc > 2) printf("%lld %ld\n", res, hi - lo + 1);
        else printf("%lld\n", res);
        memset(tape + lo, 0, hi - lo + 1);
    }
    return 0;
}
