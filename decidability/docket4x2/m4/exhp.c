/* exh.c split for parallel runs: words x = part, part + parts, ... of n cells. usage: exhp n part parts */
#include <stdio.h>
#include <stdlib.h>
#include "vis.h"
static char t[MAXT];
int main(int argc, char **argv) {
    int n = atoi(argv[1]); long part = atol(argv[2]), parts = atol(argv[3]); char w[64];
    long cnt[16] = {0}, esc = 0, deep = 0, other = 0;
    for (long x = part; x < (1L << (n - 1)); x += parts) {
        for (int i = 0; i < n - 1; i++) w[i] = (x >> i) & 1; w[n-1] = 1;
        int L; long st; int r = visit(w, n, t, &L, &st, 100000000L);
        if (r >= 1) { int g = L - n; if (g < 0 || g > 15) { other++; continue; }
            if (g >= 7 || (g >= 6 && cnt[g] < 3)) { printf("  n=%d g=%d ", n, g); for (int i = 0; i < n; i++) putchar('0' + w[i]); putchar('\n'); fflush(stdout); }
            cnt[g]++; }
        else if (r == -1) esc++; else if (r == -2) deep++; else other++;
    }
    printf("n=%d part=%ld E=%ld G=%ld other=%ld g:", n, part, esc, deep, other);
    for (int g = 0; g < 16; g++) if (cnt[g]) printf(" %d:%ld", g, cnt[g]);
    printf("\n");
}
