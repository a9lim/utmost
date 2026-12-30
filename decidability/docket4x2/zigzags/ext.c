// ext: T23 random starts (A on slot); in the non-Q phase (11 left of head at A-visits), record how far right the head goes past the initial support end
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[4][2], D[4][2], Q[4][2], H[4][2];
static unsigned long long rs = 88172645463325252ULL;
unsigned long long rnd(){ rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
#define SZ 100000
unsigned char tape[SZ];
int main(int argc, char **argv){
  char *spec = argv[1]; int trials = atoi(argv[2]), maxn = atoi(argv[3]);
  for (int q = 0; q < 4; q++) for (int s = 0; s < 2; s++){
    char *c = spec + q*7 + s*3;
    if (c[0]=='-'){ H[q][s]=1; continue; }
    H[q][s]=0; W[q][s]=c[0]-'0'; D[q][s]= c[1]=='L' ? -1 : 1; Q[q][s]=c[2]-'A';
  }
  int worst[100] = {0}; long long cyc[100] = {0};
  for (int tr = 0; tr < trials; tr++){
    int n = 2 + rnd() % (maxn - 1);
    int base = SZ/2;
    memset(tape + base - 2000, 0, 4000 + n);
    for (int i = 0; i < n; i++) tape[base+i] = rnd() & 1;
    int pos = base + rnd() % n; int q = 0; tape[pos] = 0;
    int end0 = base + n - 1, maxover = 0, seenD = 0; long long ncyc = 0;
    for (int t = 0; t < 1000000; t++){
      int s = tape[pos];
      if (H[q][s]) break;
      tape[pos] = W[q][s]; pos += D[q][s]; q = Q[q][s];
      if (pos - end0 > maxover) maxover = pos - end0;
      if (pos > base + 1500 || pos < base - 1500) break;
      if (q == 3) seenD = 1;
      if (q == 0 && seenD){ seenD = 0; ncyc++;
        // Q? any 11 strictly left of pos
        int has = 0; for (int i = base - 1500; i < pos - 1; i++) if (tape[i] && tape[i+1]) { has = 1; break; }
        if (!has) break;
      }
    }
    if (maxover > worst[n]) worst[n] = maxover;
    if (ncyc > cyc[n]) cyc[n] = ncyc;
  }
  for (int n = 2; n <= maxn; n++) printf("%d: max right overshoot %d, max cycles %lld\n", n, worst[n], cyc[n]);
}
