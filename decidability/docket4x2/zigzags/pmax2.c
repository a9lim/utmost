// T23: random starts (any state, any head pos). Track A-visits after D; at each cycle compute the left-turn cell
// (B reads 0 with left neighbour 0 -> the turn) and record max (turn cell - original end). Stop at halt / escape / 1e6 steps.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static unsigned long long rs = 88172645463325252ULL;
unsigned long long rnd(){ rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
#define SZ 400000
unsigned char tape[SZ];
int main(int argc, char **argv){
  int trials = atoi(argv[1]), maxn = atoi(argv[2]); rs ^= atoi(argv[3]);
  // T23: A0 1LB, A1 halt; B0 1LC, B1 0RC; C0 0RD, C1 0LA; D0 0RC, D1 1RB
  int W[4][2] = {{1,-1},{1,0},{0,0},{0,1}}, Dd[4][2] = {{-1,0},{-1,1},{1,-1},{1,1}}, Q[4][2] = {{1,-1},{2,2},{3,0},{2,1}};
  int worst = -1000000, worstn = 0; long long turns = 0;
  int hist[64] = {0};
  for (int tr = 0; tr < trials; tr++){
    int n = 1 + rnd() % maxn, base = SZ/2;
    memset(tape + base - 6000, 0, 12000);
    int structured = rnd() & 1;
    for (int i = 0; i < n; ) {
      int b = rnd() & 1, k = 1;
      if (structured) while ((rnd() % 10) < 7) k++;
      for (int j = 0; j < k && i < n; j++, i++) tape[base + i] = structured ? b : (rnd() & 1);
    }
    int end0 = base + n; // first fresh cell
    while (end0 > base && tape[end0 - 1] == 0) end0--;
    int pos = base + rnd() % (n + 1), q = rnd() % 4;
    for (long t = 0; t < 100000; t++){
      int s = tape[pos];
      if (q == 0 && s == 1) break;
      if (q == 1 && s == 0 && tape[pos - 1] == 0) { // left turn at pos (cell becoming 1)
        int d = pos - end0; if (d > worst) { worst = d; worstn = n; }
        turns++; int b = d + 32; if (b < 0) b = 0; if (b > 63) b = 63; hist[b]++;
      }
      tape[pos] = W[q][s]; int np = pos + Dd[q][s]; q = Q[q][s]; pos = np;
      if (pos > base + 5000 || pos < base - 5000) break;
    }
  }
  printf("turns %lld, max (turn cell - first fresh cell) %d (n=%d)\n", turns, worst, worstn);
  for (int b = 20; b < 64; b++) if (hist[b]) printf("  %d: %d\n", b - 32, hist[b]);
}
