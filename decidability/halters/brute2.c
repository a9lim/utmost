// Run listed configurations. usage: brute2 SPEC < lines "q h cells cap"  -> one steps value per line (-1 = cap reached)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define TAPE (1 << 26)
static uint8_t *tape;
int main(int argc, char **argv) {
    const char *spec = argv[1];
    int wr[8][8], mv[8][8], nx[8][8], halt[8][8];
    { int q = 0, s = 0; const char *p = spec;
      while (*p) { if (*p == '_') { q++; s = 0; p++; continue; }
        if (p[0] == '-' || p[2] == 'Z') halt[q][s] = 1;
        else { halt[q][s] = 0; wr[q][s] = p[0]-'0'; mv[q][s] = p[1]=='L' ? -1 : 1; nx[q][s] = p[2]-'A'; }
        s++; p += 3; } }
    tape = calloc(TAPE, 1);
    const int mid = TAPE / 2;
    int q, h; char cells[256]; long long cap;
    while (scanf("%d %d %255s %lld", &q, &h, cells, &cap) == 4) {
        int L = strlen(cells);
        int lo = mid, hi = mid + L - 1;
        for (int i = 0; i < L; i++) tape[mid + i] = cells[i] - '0';
        int pos = mid + h, st = q; long long steps = 0, res = -1;
        while (steps < cap) {
            int s = tape[pos]; steps++;
            if (halt[st][s]) { res = steps; break; }
            tape[pos] = wr[st][s]; pos += mv[st][s]; st = nx[st][s];
            if (pos < lo) lo = pos; if (pos > hi) hi = pos;
            if (pos <= 1 || pos >= TAPE - 2) { res = -2; break; }
        }
        printf("%lld\n", res);
        memset(tape + lo, 0, hi - lo + 1);
    }
    return 0;
}
