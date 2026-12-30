// chainret PREFIX N MS: frontier(PREFIX x): for each run print the return words' processed prefixes (one line per run with >=2 returns)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[4][2], Dd[4][2], Nx[4][2], H[4][2];
int main(int argc, char **argv) {
  char *m = "---0LB_0LC1LC_1RD0LA_1RC0RD"; char *P = argv[1]; int N = atoi(argv[2]); long MS = atol(argv[3]); int minv = argc > 4 ? atoi(argv[4]) : 2; long maxshow = argc > 5 ? atol(argv[5]) : 12;
  int LP = strlen(P);
  for (int q = 0; q < 4; q++) for (int x = 0; x < 2; x++) { char *t = m + q*7 + x*3;
    if (t[0]=='-') { H[q][x]=1; continue; } H[q][x]=0; W[q][x]=t[0]-'0'; Dd[q][x]= t[1]=='R'?1:-1; Nx[q][x]=t[2]-'A'; }
  int SZ = 1<<17, OFF = SZ/2; unsigned char *tape = malloc(SZ);
  long hist[16]; memset(hist,0,sizeof hist); int shown = 0;
  char buf[4096];
  for (long f = 0; f < (1L<<N); f++) {
    memset(tape + OFF - 30000, 0, 60000);
    tape[OFF+1] = 1;
    for (int i = 0; i < LP; i++) tape[OFF+4+i] = P[i]-'0';
    for (int i = 0; i < N; i++) tape[OFF+4+LP+i] = (f>>i)&1;
    int p = OFF, q = 2, lo = OFF, v = 0, hi = OFF+4+LP+N; int bl = 0; buf[0] = 0;
    for (long st = 0; st < MS; st++) {
      int x = tape[p];
      if (H[q][x]) break;
      tape[p] = W[q][x]; p += Dd[q][x]; q = Nx[q][x];
      if (p < lo) lo = p;
      if (p < OFF - 29000 || p > OFF + 29000) break;
      if (st > 0 && q == 2 && p <= lo && tape[p] == 0 && tape[p+1] == 1 && tape[p+2] == 0 && tape[p+3] == 0) {
        int ok = 1; for (int i = 1; i < 6 && ok; i++) if (tape[p-i]) ok = 0;
        if (ok) { v++; bl += sprintf(buf+bl, " | %d@%ld: ", p-OFF, st); int e = hi+4; while (e > p && !tape[e]) e--; for (int i = p+4; i <= e && bl < 4000; i++) bl += sprintf(buf+bl, "%d", tape[i]); }
      }
    }
    if (v >= minv && shown < maxshow) { shown++; printf("x="); for (int i = 0; i < N; i++) printf("%d", (int)((f>>i)&1)); printf(" v=%d%s\n", v, buf); }
    hist[v > 15 ? 15 : v]++;
  }
  for (int v = 0; v < 16; v++) if (hist[v]) printf(" %d:%ld", v, hist[v]); printf("\n");
}
