// vis16 SIDE L MS: SIDE=R: start C:w 0 [0] (w of L cells, left of the 0), SIDE=L: start B:[0] w. Print visit chains.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[4][2], Dd[4][2], Nx[4][2], H[4][2];
int SZ = 1<<16, OFF;
unsigned char *tape;
int main(int argc, char **argv) {
  char *m = "0LA0LB_1RB0RC_0RD---_1LA1RA"; char side = argv[1][0]; int L = atoi(argv[2]); long MS = atol(argv[3]); int show = argc > 4 ? atoi(argv[4]) : 0;
  for (int q = 0; q < 4; q++) for (int x = 0; x < 2; x++) { char *t = m + q*7 + x*3;
    if (t[0]=='-') { H[q][x]=1; continue; } H[q][x]=0; W[q][x]=t[0]-'0'; Dd[q][x]= t[1]=='R'?1:-1; Nx[q][x]=t[2]-'A'; }
  OFF = SZ/2; tape = malloc(SZ);
  long hist[20] = {0}; long endc[4] = {0};
  for (long f = 0; f < (1L<<L); f++) {
    memset(tape, 0, SZ);
    int p, q;
    if (side == 'R') { for (int i = 0; i < L; i++) tape[OFF-2-i] = (f>>i)&1; p = OFF; q = 2; }
    else { for (int i = 0; i < L; i++) tape[OFF+1+i] = (f>>i)&1; p = OFF; q = 1; }
    int lo = OFF - L - 2, hi = OFF + L + 2; int v = 0; char chain[2000]; int cl = 0; int end = 0;
    // recompute lo/hi as actual nonblank extent each time we check (cheap enough for small tapes)
    for (long st = 0; st < MS; st++) {
      int x = tape[p];
      if (H[q][x]) { end = 1; break; }
      tape[p] = W[q][x]; p += Dd[q][x]; q = Nx[q][x];
      if (p < 100 || p > SZ - 100) { end = 2; break; }
      if (q == 2 && tape[p] == 0 && tape[p-1] == 0) {
        int ok = 1; for (int i = p+1; i < p + 3000 && i < SZ; i++) if (tape[i]) { ok = 0; break; }
        if (ok) { v++; if (show && cl < 1800) { int a = p-1; int b = a; int z = 0; for (int i = a; i > a - 3000; i--) { if (tape[i]) { b = i; z = 0; } else if (++z > 40) break; }
            cl += sprintf(chain+cl, " R:"); for (int i = a; i >= b && cl < 1800; i--) cl += sprintf(chain+cl, "%d", tape[i]); } }
      }
      if (q == 1 && tape[p] == 0) {
        int ok = 1; for (int i = p-1; i > p - 3000 && i >= 0; i--) if (tape[i]) { ok = 0; break; }
        if (ok) { v++; if (show && cl < 1800) { int a = p+1; int b = a; int z = 0; for (int i = a; i < a + 3000; i++) { if (tape[i]) { b = i; z = 0; } else if (++z > 40) break; }
            cl += sprintf(chain+cl, " L:"); for (int i = a; i <= b && cl < 1800; i++) cl += sprintf(chain+cl, "%d", tape[i]); } }
      }
    }
    if (!end) end = 3;
    endc[end]++;
    hist[v > 19 ? 19 : v]++;
    if (show && v >= show) printf("w=%ld v=%d end=%d%s\n", f, v, end, chain);
  }
  for (int v = 0; v < 20; v++) if (hist[v]) printf(" %d:%ld", v, hist[v]); printf("  halt %ld far %ld run %ld\n", endc[1], endc[2], endc[3]);
}
