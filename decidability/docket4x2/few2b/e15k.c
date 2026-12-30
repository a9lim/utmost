// e15k K N MS: from C:[0] (100)^K x for all x of N cells: count runs with a return to C:[0]100 (leftmost)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[4][2], Dd[4][2], Nx[4][2], H[4][2];
int main(int argc, char **argv) {
  char *m = "---0LB_0LC1LC_1RD0LA_1RC0RD"; int K = atoi(argv[1]); int L = atoi(argv[2]); long MS = atol(argv[3]);
  int pre = argc > 4 ? atoi(argv[4]) : 0; // extra prefix code: 0 none
  for (int q = 0; q < 4; q++) for (int x = 0; x < 2; x++) { char *t = m + q*7 + x*3;
    if (t[0]=='-') { H[q][x]=1; continue; } H[q][x]=0; W[q][x]=t[0]-'0'; Dd[q][x]= t[1]=='R'?1:-1; Nx[q][x]=t[2]-'A'; }
  int SZ = 1<<16, OFF = SZ/2; unsigned char *tape = malloc(SZ);
  long ret = 0, tot = 0, outc[3] = {0,0,0};
  for (long f = 0; f < (1L<<L); f++) {
    memset(tape + OFF - 8000, 0, 16000);
    for (int k = 0; k < K; k++) tape[OFF+1+3*k] = 1;
    for (int i = 0; i < L; i++) tape[OFF+1+3*K+i] = (f >> i) & 1;
    int p = OFF, q = 2, lo = OFF, v = 0, out = 2;
    for (long s = 0; s < MS; s++) {
      int x = tape[p];
      if (H[q][x]) { out = 0; break; }
      tape[p] = W[q][x]; p += Dd[q][x]; q = Nx[q][x];
      if (p < lo) lo = p;
      if (p < OFF - 7900 || p > OFF + 7900) { out = 1; break; }
      if (s > 0 && q == 2 && p <= lo && tape[p] == 0 && tape[p+1] == 1 && tape[p+2] == 0 && tape[p+3] == 0) {
        int ok = 1; for (int i = 1; i < 6 && ok; i++) if (tape[p-i]) ok = 0;
        if (ok) { v++; if (v == 1 && ret < 5) { printf("K=%d x=", K); for (int i = 0; i < L; i++) printf("%d", (int)((f>>i)&1)); printf(" ret at %d step %ld\n", p-OFF, s); } }
      }
    }
    tot++; outc[out]++; if (v) ret++;
  }
  printf("K=%d N=%d: %ld runs, %ld return; halt %ld far %ld run %ld\n", K, L, tot, ret, outc[0], outc[1], outc[2]);
}
