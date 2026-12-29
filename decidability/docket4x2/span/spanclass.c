// spanclass SPEC L FUEL: all words of length L, head cells, states. Counts: halted; open runs that
// stayed within 40 cells of the word (bounded so far); open runs that went further (escaping).
// Also the largest excursion among halting runs.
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
  static unsigned char tape[4096]; int OFF = 2048;
  long halted = 0, bnd = 0, esc = 0; int hx = 0; long maxt = 0;
  for (long w = 0; w < (1L << L); w++) for (int p = 0; p < L; p++) for (int q0 = 0; q0 < 4; q0++) {
    int lo = OFF, hi = OFF + L - 1;
    for (int i = lo - 100; i <= hi + 100; i++) tape[i] = 0;
    for (int i = 0; i < L; i++) tape[OFF + i] = (w >> i) & 1;
    int pos = OFF + p, q = q0, mn = pos, mx = pos; long t; int out = 0;
    for (t = 0; t < FUEL; t++) {
      int i = q * 2 + tape[pos]; if (H[i]) break;
      tape[pos] = W[i]; pos += D[i]; q = N[i];
      if (pos < mn) mn = pos; if (pos > mx) mx = pos;
      if (pos < lo - 40 || pos > hi + 40) { out = 1; break; }
    }
    if (out) esc++; else if (t >= FUEL) bnd++; else { halted++; int e = (lo - mn) > (mx - hi) ? lo - mn : mx - hi; if (e > hx) hx = e; if (t > maxt) maxt = t; }
  }
  printf("%s\tL=%d\thalted=%ld\tboundedopen=%ld\tescaping=%ld\thaltexc=%d\tmaxt=%ld\n", s, L, halted, bnd, esc, hx, maxt);
}
