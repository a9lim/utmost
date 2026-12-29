/* list every word of n cells (last cell 1) whose A visit returns with growth >= G. usage: list n G */
#include <stdio.h>
#include <stdlib.h>
#include "vis.h"
static char t[MAXT];
int main(int argc, char **argv) {
    int n = atoi(argv[1]), G = atoi(argv[2]); char w[64];
    for (long x = 0; x < (1L << (n - 1)); x++) {
        for (int i = 0; i < n - 1; i++) w[i] = (x >> i) & 1; w[n-1] = 1;
        int L; long st; int r = visit(w, n, t, &L, &st, 100000000L);
        if (r >= 1 && L - n >= G) { for (int i = 0; i < n; i++) putchar('0' + w[i]); printf(" %c %d ", "?BCD"[r], L - n); for (int i = 0; i < L; i++) putchar('0' + t[i]); putchar('\n'); }
    }
}
