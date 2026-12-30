// e15m K N MS: from C:[0] (100)^K x for all x of N cells: histogram of (min head pos reached after the K R_1 moves) and outcome
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[4][2], Dd[4][2], Nx[4][2], H[4][2];
int main(int argc, char **argv) {
  char *m = "---0LB_0LC1LC_1RD0LA_1RC0RD"; int K = atoi(argv[1]); int L = atoi(argv[2]); long MS = atol(argv[3]);
  for (int q = 0; q < 4; q++) for (int x = 0; x < 2; x++) { char *t = m + q*7 + x*3;
    if (t[0]=='-') { H[q][x]=1; continue; } H[q][x]=0; W[q][x]=t[0]-'0'; Dd[q][x]= t[1]=='R'?1:-1; Nx[q][x]=t[2]-'A'; }
  int SZ = 1<<16, OFF = SZ/2; unsigned char *tape = malloc(SZ);
  long hist[2][64]; memset(hist,0,sizeof hist);
  for (long f = 0; f < (1L<<L); f++) {
    memset(tape + OFF - 8000, 0, 16000);
    for (int k = 0; k < K; k++) tape[OFF+1+3*k] = 1;
    for (int i = 0; i < L; i++) tape[OFF+1+3*K+i] = (f >> i) & 1;
    int p = OFF, q = 2, out = 1; int start = OFF + 3*K; int mn = 1<<30;
    long s;
    for (s = 0; s < MS; s++) {
      int x = tape[p];
      if (H[q][x]) { out = 0; break; }
      tape[p] = W[q][x]; p += Dd[q][x]; q = Nx[q][x];
      if (s > 3*K) { if (p < mn) mn = p; }
      if (p < OFF - 7900 || p > OFF + 7900) { out = 1; break; }
    }
    int d = start - mn; if (d < 0) d = 0; if (d > 63) d = 63;
    hist[out][d]++;
  }
  for (int o = 0; o < 2; o++) { printf("%s:", o ? "far/run" : "halt"); for (int d = 0; d < 64; d++) if (hist[o][d]) printf(" %d:%ld", d, hist[o][d]); printf("\n"); }
}
