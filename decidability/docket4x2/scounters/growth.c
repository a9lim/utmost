// Growth of left visits (deeper = L), exhaustive over words of n cells (last cell 1).
// usage: growth SPEC N0 N1 [lang]   lang 0 all, 2 no 00, 3 no 000
// prints per n and visit state: outcomes, the most cells past n the head reaches, steps.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int W[8], D[8], Q[8], H[8];
static int tape[4096];
int main(int argc, char **argv) {
  const char *s = argv[1]; int n0 = atoi(argv[2]), n1 = atoi(argv[3]);
  int lang = argc > 4 ? atoi(argv[4]) : 0;
  for (int q = 0; q < 4; q++) for (int x = 0; x < 2; x++) {
    const char *c = s + 7 * q + 3 * x; int k = 2 * q + x;
    if (c[0] == '-') { H[k] = 1; continue; }
    H[k] = 0; W[k] = c[0] - '0'; D[k] = c[1] == 'L' ? 1 : -1; Q[k] = c[2] - 'A';
  }
  int ent[4] = {0};
  for (int k = 0; k < 8; k++) if (!H[k] && D[k] == 1) ent[Q[k]] = 1;
  for (int n = n0; n <= n1; n++) {
    for (int q0 = 0; q0 < 4; q0++) {
      if (!ent[q0]) continue;
      long cnt[5] = {0}; int gmax = -99; long smax = 0; unsigned long gw = 0;
      long tot = n ? (1L << (n - 1)) : 1;
      for (long m = 0; m < tot; m++) {
        unsigned long w = n ? (m | (1UL << (n - 1))) : 0;
        int ok = 1;
        for (int i = 0; i + 1 < n && ok; i++) {
          int a = (w >> i) & 1, b = (w >> (i + 1)) & 1;
          if (lang == 2 && !a && !b) ok = 0;
          if (lang == 3 && i + 2 < n && !a && !b && !((w >> (i + 2)) & 1)) ok = 0;
        }
        if (!ok) continue;
        memset(tape, 0, sizeof(int) * (n + 600));
        for (int i = 0; i < n; i++) tape[i] = (w >> i) & 1;
        int p = 0, q = q0, deep = n - 1; long st; int out = 4;
        for (st = 0; st < 2000000; st++) {
          int k = 2 * q + tape[p];
          if (H[k]) { out = 0; break; }
          tape[p] = W[k]; p += D[k]; q = Q[k];
          if (p < 0) { out = 1; break; }
          if (p > deep) deep = p;
          if (p > n + 500) { out = 2; break; }
        }
        cnt[out]++;
        if (out <= 1) { if (deep - (n - 1) > gmax) { gmax = deep - (n - 1); gw = w; } if (st > smax) smax = st; }
      }
      printf("n=%d %c halt %ld ret %ld esc %ld ? %ld  growth %d (w=", n, 'A' + q0, cnt[0], cnt[1], cnt[2], cnt[4], gmax);
      for (int i = n - 1; i >= 0; i--) putchar('0' + ((gw >> i) & 1));
      printf(" far end first) steps %ld\n", smax);
    }
  }
  return 0;
}
