/* every word of n cells (last cell 1), n = N0..N1: the most growth of a returning A visit, with counts
   and the first word of each growth >= 5. usage: exh N0 N1 */
#include <stdio.h>
#include <stdlib.h>
#include "vis.h"
static char t[MAXT];
int main(int argc, char **argv) {
    int N0 = atoi(argv[1]), N1 = atoi(argv[2]); char w[64];
    for (int n = N0; n <= N1; n++) {
        long cnt[16] = {0}, esc = 0, deep = 0, other = 0; long maxst = 0;
        for (long x = 0; x < (1L << (n - 1)); x++) {
            for (int i = 0; i < n - 1; i++) w[i] = (x >> i) & 1; w[n-1] = 1;
            int L; long st; int r = visit(w, n, t, &L, &st, 100000000L);
            if (st > maxst) maxst = st;
            if (r >= 1) { int g = L - n; if (g < 0 || g > 15) { other++; continue; }
                if (cnt[g]++ == 0 && g >= 5) { printf("  n=%d g=%d ", n, g); for (int i = 0; i < n; i++) putchar('0' + w[i]); putchar('\n'); } }
            else if (r == -1) esc++; else if (r == -2) deep++; else other++;
        }
        printf("n=%d E=%ld G=%ld other=%ld maxsteps=%ld g:", n, esc, deep, other, maxst);
        for (int g = 0; g < 16; g++) if (cnt[g]) printf(" %d:%ld", g, cnt[g]);
        printf("\n"); fflush(stdout);
    }
}
