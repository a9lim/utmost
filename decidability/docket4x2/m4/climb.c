/* hill-climb for words whose A visit returns with the most growth. usage: climb N ITERS SEED */
#include <stdio.h>
#include <stdlib.h>
#include "vis.h"
static char t[MAXT];
static int growth(const char *w, int n, long *st) {
    int L; int r = visit(w, n, t, &L, st, 50000000L);
    if (r < 1) return -100;
    int m = n; while (m > 0 && !w[m-1]) m--;
    return L - m;
}
int main(int argc, char **argv) {
    int N = atoi(argv[1]); long IT = atol(argv[2]); srand(atoi(argv[3]));
    char w[1024], b[1024]; int best = -1000; long st;
    for (int i = 0; i < N; i++) w[i] = rand() % 4 != 0; w[N-1] = 1;
    int g = growth(w, N, &st);
    for (long it = 0; it < IT; it++) {
        memcpy(b, w, N);
        int k = 1 + rand() % 3;
        for (int j = 0; j < k; j++) { int i = rand() % (N - 1); b[i] ^= 1; }
        long st2; int g2 = growth(b, N, &st2);
        if (g2 >= g) { memcpy(w, b, N); g = g2; }
        if (g > best) { best = g; printf("%d g=%d steps=%ld ", N, g, st2); for (int i = 0; i < N; i++) putchar('0' + w[i]); putchar('\n'); fflush(stdout); }
    }
    return 0;
}
