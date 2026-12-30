// cls SPEC TRIALS MAXN FUEL: classify random runs: halt / right-escape / left-frontier visit / neither
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[4][2], D[4][2], Q[4][2], H[4][2];
static unsigned long long rs = 88172645463325252ULL;
unsigned long long rnd(){ rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
#define SZ 400000
unsigned char tape[SZ];
int main(int argc, char **argv){
  char *spec = argv[1]; int trials = atoi(argv[2]), maxn = atoi(argv[3]); int fuel = atoi(argv[4]);
  int esc_states = argc > 5 ? atoi(argv[5]) : 1; // 1: T23 (C,D escape)
  for (int q = 0; q < 4; q++) for (int s = 0; s < 2; s++){
    char *c = spec + q*7 + s*3;
    if (c[0]=='-'){ H[q][s]=1; continue; }
    H[q][s]=0; W[q][s]=c[0]-'0'; D[q][s]= c[1]=='L' ? -1 : 1; Q[q][s]=c[2]-'A';
  }
  long long cnt[4] = {0}; int shown = 0;
  for (int tr = 0; tr < trials; tr++){
    int n = 1 + rnd() % maxn;
    int base = SZ/2;
    memset(tape + base - fuel - 5, 0, 2*fuel + n + 10);
    char cs[200];
    for (int i = 0; i < n; i++){ tape[base+i] = rnd() & 1; cs[i] = '0'+tape[base+i]; }
    cs[n]=0;
    int pos = base + rnd() % n, q = rnd() % 4, h0 = pos - base, q0 = q;
    int lo = base, hi = base + n - 1; // support bounds (cells possibly nonzero)
    int t, cls = 3;
    for (t = 0; t < fuel; t++){
      int s = tape[pos];
      if (H[q][s]) { cls = 0; break; }
      tape[pos] = W[q][s]; pos += D[q][s]; q = Q[q][s];
      if (pos > hi) hi = pos; if (pos < lo) lo = pos;
      // left frontier: all cells left of pos blank
      if (pos <= lo) { int ok = 1; for (int i = lo; i < pos; i++) if (tape[i]) ok = 0; if (ok) { cls = 2; break; } }
      if (esc_states && pos >= hi && (q == 2 || q == 3)) { cls = 1; break; }
    }
    cnt[cls]++;
    if (cls == 3 && shown < 12) { shown++; printf("neither: %c %d %s\n", 'A'+q0, h0, cs); }
  }
  printf("halt %lld  resc %lld  leftfront %lld  neither %lld\n", cnt[0], cnt[1], cnt[2], cnt[3]);
}
