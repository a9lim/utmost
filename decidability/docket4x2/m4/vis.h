/* M4 0LA1LB_1RC0LA_1RB0RD_0RB--- : a left visit of A on a word (near cell first), by the machine.
   Tape cell i (i >= 0) is w[i]; the visit ends when the head steps to cell -1.
   Returns the return state (1 B, 2 C, 3 D), or -1 escape (A on a 0 past the last 1),
   -2 deep (head past len + DEEP: the glider), -3 fuel. *out_len gets the output's stripped length. */
#include <string.h>
#define MAXT 4096
#define DEEP 200
static int visit(const char *w, int n, char *t, int *out_len, long *steps, long fuel) {
    memset(t, 0, MAXT);
    for (int i = 0; i < n; i++) t[i] = w[i];
    int last = n - 1;              /* last 1 */
    while (last >= 0 && !t[last]) last--;
    int p = 0, q = 0; long s = 0;
    for (;;) {
        if (p < 0) break;
        if (p > n + DEEP || p >= MAXT - 2) { *steps = s; return -2; }
        if (s >= fuel) { *steps = s; return -3; }
        int c = t[p];
        if (q == 0 && p > last) { *steps = s; return -1; }
        s++;
        switch (q * 2 + c) {
        case 0: t[p] = 0; p++; q = 0; break;          /* A0 0LA */
        case 1: t[p] = 1; p++; q = 1; break;          /* A1 1LB */
        case 2: t[p] = 1; p--; q = 2; if (p + 1 > last) last = p + 1; break; /* B0 1RC */
        case 3: t[p] = 0; p++; q = 0; break;          /* B1 0LA */
        case 4: t[p] = 1; p--; q = 1; if (p + 1 > last) last = p + 1; break; /* C0 1RB */
        case 5: t[p] = 0; p--; q = 3; break;          /* C1 0RD */
        case 6: t[p] = 0; p--; q = 1; break;          /* D0 0RB */
        case 7: *steps = s; return -4;                 /* D1 halt: never inside a left visit */
        }
        if (t[last] == 0) { while (last >= 0 && !t[last]) last--; }
    }
    int L = MAXT - 1; while (L >= 0 && !t[L]) L--;
    *out_len = L + 1; *steps = s;
    return q;
}
