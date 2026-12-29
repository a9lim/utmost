// Random left visits (deeper = L) on no-00 words (lang 2) or all words (0), lengths n0..n1.
// usage: rndvis SPEC n0 n1 samples lang seed [bias]   bias: percent of 1s (default 50)
// prints the most growth (head cells past the word), the slowest visit, and any visit that
// neither halts nor returns within the fuel (2e7 steps) or goes 3000 cells deep.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int W[8], D[8], Q[8], H[8];
static unsigned char tape[8192];
static unsigned long long rs = 88172645463325252ULL;
static unsigned long long rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
int main(int argc, char **argv) {
  const char *s = argv[1]; int n0 = atoi(argv[2]), n1 = atoi(argv[3]); long S = atol(argv[4]);
  int lang = atoi(argv[5]); rs ^= (unsigned long long)atol(argv[6]) * 2654435761ULL; int bias = argc > 7 ? atoi(argv[7]) : 50;
  for (int q = 0; q < 4; q++) for (int x = 0; x < 2; x++) {
    const char *c = s + 7 * q + 3 * x; int k = 2 * q + x;
    if (c[0] == '-') { H[k] = 1; continue; }
    H[k] = 0; W[k] = c[0] - '0'; D[k] = c[1] == 'L' ? 1 : -1; Q[k] = c[2] - 'A';
  }
  int ent[4] = {0};
  for (int k = 0; k < 8; k++) if (!H[k] && D[k] == 1) ent[Q[k]] = 1;
  int gmax = -1; long smax = 0; long odd = 0, ret = 0, hal = 0;
  for (long it = 0; it < S; it++) {
    int n = n0 + rnd() % (n1 - n0 + 1);
    memset(tape, 0, n + 4000);
    for (int i = 0; i < n; i++) {
      int x = (int)(rnd() % 100) < bias;
      if (lang == 2 && i && !tape[i - 1] && !x) x = 1;
      tape[i] = x;
    }
    tape[n - 1] = 1;
    for (int q0 = 0; q0 < 4; q0++) {
      if (!ent[q0]) continue;
      unsigned char t[8192]; memcpy(t, tape, n + 4000);
      int p = 0, q = q0, deep = 0; long st; int out = 3;
      for (st = 0; st < 20000000; st++) {
        int k = 2 * q + t[p];
        if (H[k]) { out = 0; break; }
        t[p] = W[k]; p += D[k]; q = Q[k];
        if (p < 0) { out = 1; break; }
        if (p > deep) { deep = p; if (deep > n + 3000) { out = 2; break; } }
      }
      if (out == 0) hal++; else if (out == 1) ret++;
      if (out <= 1) { if (deep - (n - 1) > gmax) gmax = deep - (n - 1); if (st > smax) smax = st; }
      else { odd++; if (odd <= 5) { printf("non-ending %s q=%c n=%d: ", out == 2 ? "deep" : "fuel", 'A' + q0, n); for (int i = 0; i < n; i++) putchar('0' + tape[i]); putchar('\n'); } }
    }
  }
  printf("halt %ld return %ld non-ending %ld  most growth %d  slowest %ld steps\n", hal, ret, odd, gmax, smax);
  return 0;
}
