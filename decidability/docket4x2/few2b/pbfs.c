// pbfs P N MS: frontier(P x), all x of N cells; print unique processed prefixes of the FIRST return word (read region only)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[4][2], Dd[4][2], Nx[4][2], H[4][2];
int main(int argc, char **argv) {
  char *m = "---0LB_0LC1LC_1RD0LA_1RC0RD"; char *P = argv[1]; int N = atoi(argv[2]); long MS = atol(argv[3]);
  if (P[0] == '-') P = "";
  int LP = strlen(P);
  for (int q = 0; q < 4; q++) for (int x = 0; x < 2; x++) { char *t = m + q*7 + x*3;
    if (t[0]=='-') { H[q][x]=1; continue; } H[q][x]=0; W[q][x]=t[0]-'0'; Dd[q][x]= t[1]=='R'?1:-1; Nx[q][x]=t[2]-'A'; }
  int SZ = 1<<17, OFF = SZ/2; unsigned char *tape = malloc(SZ);
  for (long f = 0; f < (1L<<N); f++) {
    memset(tape + OFF - 30000, 0, 60000);
    tape[OFF+1] = 1;
    for (int i = 0; i < LP; i++) tape[OFF+4+i] = P[i]-'0';
    for (int i = 0; i < N; i++) tape[OFF+4+LP+i] = (f>>i)&1;
    int p = OFF, q = 2, lo = OFF, hi = OFF+3;
    for (long st = 0; st < MS; st++) {
      int x = tape[p];
      if (H[q][x]) break;
      tape[p] = W[q][x]; p += Dd[q][x]; q = Nx[q][x];
      if (p < lo) lo = p; if (p > hi) hi = p;
      if (p < OFF - 29000 || p > OFF + 29000) break;
      if (st > 0 && q == 2 && p <= lo && tape[p] == 0 && tape[p+1] == 1 && tape[p+2] == 0 && tape[p+3] == 0) {
        int ok = 1; for (int i = 1; i < 6 && ok; i++) if (tape[p-i]) ok = 0;
        if (ok) {
          if (hi >= OFF + 4 + LP + N - 1) { printf("TRUNC\n"); break; }
          for (int i = p+4; i <= hi; i++) printf("%d", tape[i]); printf("\n"); break; }
      }
    }
  }
}
