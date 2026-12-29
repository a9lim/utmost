/* print every word to N cells (last cell 1) with the visit's result, for checking against rec.py */
#include <stdio.h>
#include <stdlib.h>
#include "vis.h"
static char t[MAXT];
int main(int argc, char **argv) {
    int N = atoi(argv[1]); char w[64];
    for (int n = 1; n <= N; n++) for (long x = 0; x < (1L << (n - 1)); x++) {
        for (int i = 0; i < n - 1; i++) w[i] = (x >> i) & 1; w[n-1] = 1;
        int L; long st; int r = visit(w, n, t, &L, &st, 10000000L);
        for (int i = 0; i < n; i++) putchar('0' + w[i]);
        if (r >= 1) { printf(" %c ", "?BCD"[r]); for (int i = 0; i < L; i++) putchar('0' + t[i]); putchar('\n'); }
        else printf(" %s\n", r == -1 ? "E" : r == -2 ? "G" : "?");
    }
}
