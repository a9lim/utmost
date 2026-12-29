/* random words with few runs (lengths up to RMAX) appended to a fixed far end; report growth >= 7.
   usage: runs NRUNS RMAX SAMPLES SEED [FAR] */
#include <stdio.h>
#include <stdlib.h>
#include "vis.h"
static char t[MAXT];
int main(int argc, char **argv) {
    int NR = atoi(argv[1]), RM = atoi(argv[2]); long S = atol(argv[3]); srand(atoi(argv[4]));
    const char *far = argc > 5 ? argv[5] : "";
    char w[2048]; int best = 0; long hist[32] = {0};
    for (long s = 0; s < S; s++) {
        int n = 0;
        for (int r = 0; r < NR; r++) {
            int a = 1 + rand() % RM, z = 1 + rand() % (r % 2 ? 6 : RM);
            for (int i = 0; i < a; i++) w[n++] = 1;
            for (int i = 0; i < z; i++) w[n++] = 0;
        }
        for (const char *c = far; *c; c++) w[n++] = *c - '0';
        while (n > 0 && !w[n-1]) n--;
        if (n == 0) continue;
        int L; long st; int r = visit(w, n, t, &L, &st, 100000000L);
        if (r < 1) continue;
        int g = L - n; if (g >= 0 && g < 32) hist[g]++;
        if (g > best || g >= 7) { if (g > best) best = g; printf("g=%d n=%d ", g, n); for (int i = 0; i < n; i++) putchar('0' + w[i]); putchar('\n'); fflush(stdout); }
    }
    for (int g = 0; g < 32; g++) if (hist[g]) printf(" %d:%ld", g, hist[g]); printf("\n");
}
