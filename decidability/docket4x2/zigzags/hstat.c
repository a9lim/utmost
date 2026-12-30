// hstat SPEC TRIALS MAXN FUEL: random starts; for halting runs, report max time between new-leftmost events
// and halting time, per tape length. Also report max halting time.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[4][2], D[4][2], Q[4][2], H[4][2];
static unsigned long long rs = 88172645463325252ULL;
unsigned long long rnd(){ rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
#define SZ 200000
unsigned char tape[SZ];
int main(int argc, char **argv){
  char *spec = argv[1]; int trials = atoi(argv[2]), maxn = atoi(argv[3]); int fuel = atoi(argv[4]);
  for (int q = 0; q < 4; q++) for (int s = 0; s < 2; s++){
    char *c = spec + q*7 + s*3;
    if (c[0]=='-'){ H[q][s]=1; continue; }
    H[q][s]=0; W[q][s]=c[0]-'0'; D[q][s]= c[1]=='L' ? -1 : 1; Q[q][s]=c[2]-'A';
  }
  int worstgap[200] = {0}, worstT[200] = {0}; long long halts=0;
  char best[200][100]; char bestT[200][100];
  for (int tr = 0; tr < trials; tr++){
    int n = 1 + rnd() % maxn;
    memset(tape + SZ/2 - 2*fuel/2 - 10 > tape ? tape : tape, 0, 0);
    int base = SZ/2;
    for (int i = base - fuel - 5; i < base + fuel + n + 5; i++) if (i>=0 && i<SZ) tape[i]=0;
    char cs[100];
    for (int i = 0; i < n; i++){ tape[base+i] = rnd() & 1; cs[i] = '0'+tape[base+i]; }
    cs[n]=0;
    int pos = base + rnd() % n, q = rnd() % 4, h0 = pos - base, q0 = q;
    int lo = pos, last = 0, gap = 0, t;
    for (t = 0; t < fuel; t++){
      int s = tape[pos];
      if (H[q][s]) break;
      tape[pos] = W[q][s]; pos += D[q][s]; q = Q[q][s];
      if (pos < lo){ lo = pos; if (t - last > gap) gap = t - last; last = t; }
    }
    if (t < fuel){
      halts++;
      if (t - last > gap) gap = t - last;
      if (gap > worstgap[n]){ worstgap[n] = gap; sprintf(best[n], "%c %d %s T=%d", 'A'+q0, h0, cs, t); }
      if (t > worstT[n]){ worstT[n] = t; sprintf(bestT[n], "%c %d %s", 'A'+q0, h0, cs); }
    }
  }
  printf("halts %lld\n", halts);
  for (int n = 1; n <= maxn; n++) printf("%d gap %d (%s)  T %d (%s)\n", n, worstgap[n], best[n], worstT[n], bestT[n]);
}
