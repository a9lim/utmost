#include <stdio.h>
#include <string.h>
// zigzag 4 visits: overshoot past the word, all words up to N cells, states A,B,C
// T: A0 halt, A1 1LB, B0 1LC, B1 0LB, C0 1RD, C1 0LA, D0 0RD, D1 1RC ; deeper = machine-left = +1
static int W[4][2] = {{-1,1},{1,0},{1,0},{0,1}};
static int Mv[4][2] = {{0,1},{1,1},{-1,1},{-1,-1}}; // +1 deeper
static int Nx[4][2] = {{-1,1},{2,1},{3,0},{3,2}};
int main(int argc, char **argv) {
  int N = 22;
  static unsigned char tape[4096];
  for (int L = 1; L <= N; L++) {
    int maxover = -100; long maxsteps = 0; long unres = 0; unsigned long arg = 0; int argq = 0;
    for (unsigned long w = 1UL << (L-1); w < (1UL << L); w++) {  // last cell 1
      for (int q0 = 0; q0 < 3; q0++) {
        memset(tape, 0, L + 400);
        for (int i = 0; i < L; i++) tape[i] = (w >> i) & 1;
        int pos = 0, q = q0, mp = 0; long k = 0;
        for (k = 0; k < 10000000; k++) {
          int s = tape[pos];
          if (q == 0 && s == 0) break;
          tape[pos] = W[q][s]; int m = Mv[q][s]; q = Nx[q][s]; pos += m;
          if (pos > mp) mp = pos;
          if (pos < 0 || pos > L + 380) break;
        }
        if (pos > L + 380 || k >= 10000000) unres++;
        if (mp - L > maxover) { maxover = mp - L; arg = w; argq = q0; }
        if (k > maxsteps) maxsteps = k;
      }
    }
    printf("%d maxover %d maxsteps %ld unresolved %ld  arg q=%c w=", L, maxover, maxsteps, unres, "ABC"[argq]);
    for (int i = 0; i < L; i++) putchar('0' + ((arg >> i) & 1));
    putchar('\n'); fflush(stdout);
  }
}
