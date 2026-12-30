// Brute-force halting times for every start configuration of exact span L.
// usage: brute SPEC L CAP [q h]   -> lines "q h cells steps"  (steps = -1 at cap)
// A configuration of span L: state q, L cells, head index h; cells are exactly
// the hull of the head and the nonblank cells.
// Conventions: halt transition costs one step, tape unchanged.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define TAPE (1 << 23)
static uint8_t tape[TAPE];

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage\n"); return 1; }
    const char *spec = argv[1];
    int L = atoi(argv[2]);
    long long cap = atoll(argv[3]);
    int only_q = argc > 5 ? atoi(argv[4]) : -1;
    int only_h = argc > 5 ? atoi(argv[5]) : -1;
    int wr[8][8], mv[8][8], nx[8][8], halt[8][8];
    int nstates = 0, nsym = 0;
    {
        int q = 0, s = 0;
        const char *p = spec;
        while (*p) {
            if (*p == '_') { q++; s = 0; p++; continue; }
            if (p[0] == '-' || p[2] == 'Z') halt[q][s] = 1;
            else { halt[q][s] = 0; wr[q][s] = p[0] - '0'; mv[q][s] = p[1] == 'L' ? -1 : 1; nx[q][s] = p[2] - 'A'; }
            s++; if (s > nsym) nsym = s;
            p += 3;
        }
        nstates = q + 1;
    }
    long long total = 1;
    for (int i = 0; i < L; i++) total *= nsym;
    int cells[64];
    const int mid = TAPE / 2;
    for (int q = 0; q < nstates; q++) {
        if (only_q >= 0 && q != only_q) continue;
        for (int h = 0; h < L; h++) {
            if (only_h >= 0 && h != only_h) continue;
            for (long long code = 0; code < total; code++) {
                long long c = code;
                for (int i = L - 1; i >= 0; i--) { cells[i] = c % nsym; c /= nsym; }
                if (cells[0] == 0 && h != 0) continue;
                if (cells[L - 1] == 0 && h != L - 1) continue;
                int lo = mid, hi = mid + L - 1;
                for (int i = 0; i < L; i++) tape[mid + i] = cells[i];
                int pos = mid + h, st = q;
                long long steps = 0;
                long long res = -1;
                while (steps < cap) {
                    int s = tape[pos];
                    steps++;
                    if (halt[st][s]) { res = steps; break; }
                    tape[pos] = wr[st][s];
                    pos += mv[st][s];
                    st = nx[st][s];
                    if (pos < lo) lo = pos;
                    if (pos > hi) hi = pos;
                    if (pos <= 1 || pos >= TAPE - 2) { res = -2; break; }
                }
                printf("%d %d ", q, h);
                for (int i = 0; i < L; i++) putchar('0' + cells[i]);
                printf(" %lld\n", res);
                memset(tape + lo, 0, hi - lo + 1);
            }
        }
    }
    return 0;
}
