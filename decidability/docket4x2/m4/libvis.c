#include "vis.h"
static char tt[MAXT];
/* w as '0'/'1' chars; returns state (1..3) or negative; out gets '0'/'1' chars, *L its length */
int visit_s(const char *w, int n, char *out, int *L, long *steps, long fuel) {
    char b[MAXT]; for (int i = 0; i < n; i++) b[i] = w[i] - '0';
    int r = visit(b, n, tt, L, steps, fuel);
    if (r >= 1) for (int i = 0; i < *L; i++) out[i] = '0' + tt[i];
    return r;
}
