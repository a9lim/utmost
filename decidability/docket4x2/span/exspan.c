// exspan SPEC LMAX FUEL: every word of length L <= LMAX, every head cell, every state:
// does it halt within FUEL, and how far left / right of the word does the head go.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[8], D[8], N[8], H[8];
int main(int argc, char **argv) {
  char *s = argv[1]; int LMAX = atoi(argv[2]); long FUEL = atol(argv[3]);
  for (int q = 0; q < 4; q++) for (int b = 0; b < 2; b++) {
    char *c = s + q * 7 + b * 3; int i = q * 2 + b;
    if (c[0] == '-') { H[i] = 1; continue; }
    H[i] = 0; W[i] = c[0] - '0'; D[i] = c[1] == 'R' ? 1 : -1; N[i] = c[2] - 'A';
  }
  static unsigned char tape[1 << 16]; int OFF = 1 << 15;
  for (int L = 1; L <= LMAX; L++) {
    int ml = 0, mr = 0, open = 0; long maxt = 0; int mlq[4] = {0}, mrq[4] = {0};
    long cnt = 0;
    for (long w = 0; w < (1L << L); w++) for (int p = 0; p < L; p++) for (int q0 = 0; q0 < 4; q0++) {
      int lo = OFF, hi = OFF + L - 1;
      for (int i = lo - 300; i <= hi + 300; i++) tape[i] = 0;
      for (int i = 0; i < L; i++) tape[OFF + i] = (w >> i) & 1;
      int pos = OFF + p, q = q0, mn = pos, mx = pos; long t;
      for (t = 0; t < FUEL; t++) {
        int i = q * 2 + tape[pos];
        if (H[i]) break;
        tape[pos] = W[i]; pos += D[i]; q = N[i];
        if (pos < mn) mn = pos; if (pos > mx) mx = pos;
        if (pos < lo - 250 || pos > hi + 250) { t = FUEL; break; }
      }
      cnt++;
      if (t >= FUEL) { open++; continue; }
      if (t > maxt) maxt = t;
      if (lo - mn > ml) ml = lo - mn; if (mx - hi > mr) mr = mx - hi;
      if (lo - mn > mlq[q0]) mlq[q0] = lo - mn; if (mx - hi > mrq[q0]) mrq[q0] = mx - hi;
    }
    printf("L=%2d runs=%ld open=%d maxt=%ld left=%d right=%d  per start state L:%d%d%d%d R:%d%d%d%d\n", L, cnt, open, maxt, ml, mr,
      mlq[0], mlq[1], mlq[2], mlq[3], mrq[0], mrq[1], mrq[2], mrq[3]);
    fflush(stdout);
  }
}
