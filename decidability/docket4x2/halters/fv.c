// fv SPEC L CAP: over every start of span L, the most visits to the frontier (a step that puts the
// head on a blank cell with only blanks beyond it, on either side) in one halting run, split
// left / right, and the start that has the most.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static int W[4][2], Dm[4][2], Q[4][2], H[4][2], m;
static void parse(const char *s) {
  int q = 0, k = 0;
  for (const char *p = s; *p;) {
    if (*p == '_') { q++; k = 0; p++; continue; }
    if (p[0] == '-') H[q][k] = 1;
    else { H[q][k] = 0; W[q][k] = p[0] - '0'; Dm[q][k] = p[1] == 'L' ? -1 : 1; Q[q][k] = p[2] - 'A'; }
    k++; p += 3;
  }
  m = q + 1;
}
#define TL 8192
static unsigned char tape[TL];
int main(int argc, char **argv) {
  parse(argv[1]);
  int L = atoi(argv[2]);
  long cap = atol(argv[3]);
  int best = 0, bl = 0, br = 0; char desc[256] = "";
  for (long w = 0; w < (1L << L); w++)
    for (int h = 0; h < L; h++)
      for (int q0 = 0; q0 < m; q0++) {
        memset(tape, 0, TL);
        int base = TL / 2;
        for (int i = 0; i < L; i++) tape[base + i] = (w >> i) & 1;
        // support bounds: lo = leftmost nonblank, hi = rightmost nonblank (tracked conservatively)
        int lo = base, hi = base + L - 1;
        while (lo <= hi && !tape[lo]) lo++;
        while (hi >= lo && !tape[hi]) hi--;
        int pos = base + h, q = q0, nl = 0, nr = 0;
        long t;
        for (t = 0; t < cap; t++) {
          int s = tape[pos];
          if (H[q][s]) break;
          tape[pos] = W[q][s];
          if (W[q][s]) { if (lo > hi) lo = hi = pos; if (pos < lo) lo = pos; if (pos > hi) hi = pos; }
          pos += Dm[q][s]; q = Q[q][s];
          if (lo > hi) continue;
          if (pos > hi) nr++;
          if (pos < lo) nl++;
          if (pos < 2 || pos > TL - 3) { t = cap; break; }
        }
        if (t >= cap) { printf("open?\n"); continue; }
        if (nl + nr > best) {
          best = nl + nr; bl = nl; br = nr;
          char *d = desc; d += sprintf(d, "%c:", 'A' + q0);
          for (int i = 0; i < L; i++) { if (i == h) d += sprintf(d, "[%d]", (int)((w >> i) & 1)); else d += sprintf(d, "%d", (int)((w >> i) & 1)); }
        }
      }
  printf("L=%d most frontier visits %d (left %d, right %d)  %s\n", L, best, bl, br, desc);
  return 0;
}
