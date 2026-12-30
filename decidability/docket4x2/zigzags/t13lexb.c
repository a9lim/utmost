// T13 0LB---_0LC0RD_1LD1LB_1RB1LA. Snapshots at frontier visits on side S (L: head left of all 1s, R: right).
// Between consecutive snapshots (skipping the first), compare the tape from the FAR end inward; report first-diff kind,
// split by whether the far end moved.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static unsigned long long rs = 88172645463325252ULL;
unsigned long long rnd(){ rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
#define SZ 20000
unsigned char tape[SZ], prev[SZ];
int W[4][2] = {{0,-1},{0,0},{1,1},{1,1}}, Dd[4][2] = {{-1,0},{-1,1},{-1,-1},{1,-1}}, Q[4][2] = {{1,-1},{2,3},{3,1},{1,0}};
int main(int argc, char **argv){
  int trials = atoi(argv[1]), maxn = atoi(argv[2]); rs ^= atoi(argv[3]); int left = argv[4][0] == 'L'; long steps = atol(argv[5]);
  long cnt[2][3] = {{0}}; // [far moved][same, 0->1, 1->0]
  long halts = 0; int shown = 0;
  for (int tr = 0; tr < trials; tr++){
    int n = 2 + rnd() % (maxn - 1), base = SZ/2;
    memset(tape, 0, SZ);
    for (int i = 0; i < n; i++) tape[base + i] = rnd() & 1;
    int lo = base, hi = base + n - 1;
    while (lo <= hi && !tape[lo]) lo++;
    while (hi >= lo && !tape[hi]) hi--;
    if (lo > hi) continue;
    int pos = base + rnd() % n, q = rnd() % 4;
    int nsnap = 0, plo = 0, phi = 0, wasout = 0; memset(prev, 0, SZ);
    for (long t = 0; t < steps; t++){
      int s = tape[pos];
      if (W[q][s] < 0) { halts++; break; }
      tape[pos] = W[q][s];
      if (W[q][s]) { if (pos < lo) lo = pos; if (pos > hi) hi = pos; }
      else { while (lo <= hi && !tape[lo]) lo++; while (hi >= lo && !tape[hi]) hi--; }
      pos += Dd[q][s]; q = Q[q][s];
      if (pos < 10 || pos > SZ - 10) break;
      if (lo > hi) break;
      int out = (left && pos < lo) || (!left && pos > hi);
      if (out && !wasout) {
        if (nsnap >= 2) {
          int moved = left ? (hi != phi) : (lo != plo);
          int a = lo < plo ? lo : plo, b = hi > phi ? hi : phi, kind = 0;
          if (left) { for (int i = b; i >= a + EX; i--) if (tape[i] != prev[i]) { kind = prev[i] == 0 ? 1 : 2; break; } }
          else { for (int i = a; i <= b - EX; i++) if (tape[i] != prev[i]) { kind = prev[i] == 0 ? 1 : 2; break; } }
          cnt[moved][kind]++;
          if (kind == 2 && shown < 6) { shown++;
            printf("snap %d t=%ld q=%c pos-lo=%d\n  prev: ", nsnap, t, 'A'+q, pos-lo);
            for (int i = a - 1; i <= b; i++) putchar('0' + prev[i]); printf("\n  now : ");
            for (int i = a - 1; i <= b; i++) putchar(i == pos ? '*' : '0' + tape[i]); printf("\n"); }
        }
        if (nsnap) memset(prev + plo - 2, 0, phi - plo + 5);
        memcpy(prev + lo - 2, tape + lo - 2, hi - lo + 5);
        // clear stale prev outside: keep a margin by zeroing previous range first
        nsnap++; plo = lo; phi = hi;
      }
      wasout = out;
    }
  }
  printf("halts %ld | far fixed: same %ld, 0->1 %ld, 1->0 %ld | far moved: same %ld, 0->1 %ld, 1->0 %ld\n",
    halts, cnt[0][0], cnt[0][1], cnt[0][2], cnt[1][0], cnt[1][1], cnt[1][2]);
}
