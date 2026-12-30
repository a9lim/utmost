// rndk PREFIX LEN TRIALS MS SEED: frontier(PREFIX x) with random x of LEN cells; count runs with a return
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[4][2], Dd[4][2], Nx[4][2], H[4][2];
static unsigned long long s_;
static unsigned rnd() { s_ ^= s_ << 13; s_ ^= s_ >> 7; s_ ^= s_ << 17; return (unsigned)s_; }
int main(int argc, char **argv) {
  char *m = "---0LB_0LC1LC_1RD0LA_1RC0RD"; char *P = argv[1]; int L = atoi(argv[2]); long T = atol(argv[3]); long MS = atol(argv[4]); s_ = atoll(argv[5]) * 2654435761ULL + 7;
  int LP = strlen(P);
  for (int q = 0; q < 4; q++) for (int x = 0; x < 2; x++) { char *t = m + q*7 + x*3;
    if (t[0]=='-') { H[q][x]=1; continue; } H[q][x]=0; W[q][x]=t[0]-'0'; Dd[q][x]= t[1]=='R'?1:-1; Nx[q][x]=t[2]-'A'; }
  int SZ = 1<<20, OFF = SZ/2; unsigned char *tape = malloc(SZ); unsigned char *r = malloc(L);
  long ret = 0;
  for (long tr = 0; tr < T; tr++) {
    int dens = rnd() % 8 + 1;
    for (int i = 0; i < L; i++) r[i] = (rnd() % 9) < dens;
    memset(tape + OFF - 200000, 0, 400000);
    tape[OFF+1] = 1; for (int i = 0; i < LP; i++) tape[OFF+4+i] = P[i]-'0';
    for (int i = 0; i < L; i++) tape[OFF+4+LP+i] = r[i];
    int p = OFF, q = 2, lo = OFF;
    for (long st = 0; st < MS; st++) {
      int x = tape[p];
      if (H[q][x]) break;
      tape[p] = W[q][x]; p += Dd[q][x]; q = Nx[q][x];
      if (p < lo) lo = p;
      if (p < OFF - 190000 || p > OFF + 190000) break;
      if (st > 0 && q == 2 && p <= lo && tape[p] == 0 && tape[p+1] == 1 && tape[p+2] == 0 && tape[p+3] == 0) {
        int ok = 1; for (int i = 1; i < 6 && ok; i++) if (tape[p-i]) ok = 0;
        if (ok) { ret++; printf("ret x="); for (int i = 0; i < L; i++) printf("%d", r[i]); printf("\n"); break; }
      }
    }
  }
  printf("%s L=%d returns %ld/%ld\n", P, L, ret, T);
}
