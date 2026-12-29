// spanmax SPEC L FUEL: over all words of length L, head cells, states, run FUEL steps (or to halt);
// the largest excursion beyond the word over all runs, halting or not, and over the open runs.
#include <stdio.h>
#include <stdlib.h>
int W[8], D[8], N[8], H[8];
int main(int argc, char **argv) {
  char *s = argv[1]; int L = atoi(argv[2]); long FUEL = atol(argv[3]);
  for (int q = 0; q < 4; q++) for (int b = 0; b < 2; b++) {
    char *c = s + q * 7 + b * 3; int i = q * 2 + b;
    if (c[0] == '-') { H[i] = 1; continue; }
    H[i] = 0; W[i] = c[0] - '0'; D[i] = c[1] == 'R' ? 1 : -1; N[i] = c[2] - 'A';
  }
  static unsigned char tape[1 << 20]; int OFF = 1 << 19;
  int all = 0, op = 0; long nopen = 0;
  for (long w = 0; w < (1L << L); w++) for (int p = 0; p < L; p++) for (int q0 = 0; q0 < 4; q0++) {
    int lo = OFF, hi = OFF + L - 1;
    for (int i = 0; i < L; i++) tape[OFF + i] = (w >> i) & 1;
    int pos = OFF + p, q = q0, mn = pos, mx = pos; long t;
    for (t = 0; t < FUEL; t++) {
      int i = q * 2 + tape[pos]; if (H[i]) break;
      tape[pos] = W[i]; pos += D[i]; q = N[i];
      if (pos < mn) mn = pos; if (pos > mx) mx = pos;
      if (pos <= 1000 || pos >= (1 << 20) - 1000) { t = FUEL; break; }
    }
    int e = (lo - mn) > (mx - hi) ? lo - mn : mx - hi;
    if (e > all) all = e;
    if (t >= FUEL) { nopen++; if (e > op) op = e; }
    for (int i = mn; i <= mx; i++) tape[i] = 0;
  }
  printf("%s L=%d maxexc=%d open=%ld openexc=%d\n", s, L, all, nopen, op);
}
