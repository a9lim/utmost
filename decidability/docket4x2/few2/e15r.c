// e15r N MS : print r (and the word right of the frontier at the return) for every r of N cells that returns to E
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[4][2], Dd[4][2], Nx[4][2], H[4][2];
int main(int argc, char **argv) {
  char *m = "---0LB_0LC1LC_1RD0LA_1RC0RD"; int L = atoi(argv[1]); long MS = atol(argv[2]);
  for (int q = 0; q < 4; q++) for (int x = 0; x < 2; x++) { char *t = m + q*7 + x*3;
    if (t[0]=='-') { H[q][x]=1; continue; } H[q][x]=0; W[q][x]=t[0]-'0'; Dd[q][x]= t[1]=='R'?1:-1; Nx[q][x]=t[2]-'A'; }
  int SZ = 1<<16, OFF = SZ/2; unsigned char *tape = malloc(SZ);
  for (long f = 0; f < (1L<<L); f++) {
    memset(tape + OFF - 4000, 0, 8000 + L);
    tape[OFF+1] = 1; for (int i = 0; i < L; i++) tape[OFF+4+i] = (f >> i) & 1;
    int p = OFF, q = 2, lo = OFF, hi = OFF + 4 + L;
    for (long s = 0; s < MS; s++) {
      int x = tape[p];
      if (H[q][x]) break;
      tape[p] = W[q][x]; p += Dd[q][x]; q = Nx[q][x];
      if (p < lo) lo = p; if (p > hi) hi = p;
      if (p < OFF - 3900 || p > OFF + 3900) break;
      if (q == 2 && p <= lo && tape[p] == 0 && tape[p+1] == 1 && tape[p+2] == 0 && tape[p+3] == 0) {
        int ok = 1; for (int i = 1; i < 6 && ok; i++) if (tape[p-i]) ok = 0;
        if (ok) { printf("100"); for (int i = 0; i < L; i++) printf("%d", (int)((f>>i)&1)); printf(" -> at %+d after %ld: ", p - OFF, s + 1);
          int e = hi + 2; while (e > p && !tape[e]) e--; for (int i = p + 1; i <= e; i++) printf("%d", tape[i]); printf("\n"); break; }
      }
    }
  }
}
