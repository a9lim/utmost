// spansurvey SPEC FUEL: for L = 4, 6, 8, 10, all words, head cells and start states:
// open (no halt within FUEL, head within 200 cells), esc (head 200 cells beyond), and over the
// halting runs the longest time and the largest excursion beyond the word.
#include <stdio.h>
#include <stdlib.h>
int W[8], D[8], N[8], H[8];
int main(int argc, char **argv) {
  char *s = argv[1]; long FUEL = atol(argv[2]);
  for (int q = 0; q < 4; q++) for (int b = 0; b < 2; b++) {
    char *c = s + q * 7 + b * 3; int i = q * 2 + b;
    if (c[0] == '-') { H[i] = 1; continue; }
    H[i] = 0; W[i] = c[0] - '0'; D[i] = c[1] == 'R' ? 1 : -1; N[i] = c[2] - 'A';
  }
  static unsigned char tape[4096]; int OFF = 2048;
  printf("%s", s);
  for (int L = 4; L <= 10; L += 2) {
    long open = 0, esc = 0, maxt = 0; int hx = 0;
    for (long w = 0; w < (1L << L); w++) for (int p = 0; p < L; p++) for (int q0 = 0; q0 < 4; q0++) {
      int lo = OFF, hi = OFF + L - 1;
      for (int i = 0; i < L; i++) tape[OFF + i] = (w >> i) & 1;
      int pos = OFF + p, q = q0, mn = pos, mx = pos; long t; int out = 0;
      for (t = 0; t < FUEL; t++) {
        int i = q * 2 + tape[pos]; if (H[i]) break;
        tape[pos] = W[i]; pos += D[i]; q = N[i];
        if (pos < mn) { mn = pos; if (pos < lo - 200) { out = 1; break; } }
        if (pos > mx) { mx = pos; if (pos > hi + 200) { out = 1; break; } }
      }
      if (out) esc++; else if (t >= FUEL) open++;
      else { int e = (lo - mn) > (mx - hi) ? lo - mn : mx - hi; if (e > hx) hx = e; if (t > maxt) maxt = t; }
      for (int i = mn; i <= mx; i++) tape[i] = 0;
    }
    printf("\tL%d:o%ld,e%ld,t%ld,x%d", L, open, esc, maxt, hx);
  }
  printf("\n");
}
