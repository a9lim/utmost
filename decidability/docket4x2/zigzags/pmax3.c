// T23: per phase (fixed nearest barrier at A-visits), turn cells vs the end at the phase's first A-visit.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static unsigned long long rs = 88172645463325252ULL;
unsigned long long rnd(){ rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
#define SZ 40000
unsigned char tape[SZ];
int main(int argc, char **argv){
  int trials = atoi(argv[1]), maxn = atoi(argv[2]); rs ^= atoi(argv[3]); int esc = argc > 4 ? atoi(argv[4]) : 1;
  int W[4][2] = {{1,-1},{1,0},{0,0},{0,1}}, Dd[4][2] = {{-1,0},{-1,1},{1,-1},{1,1}}, Q[4][2] = {{1,-1},{2,2},{3,0},{2,1}};
  if (!esc) { Q[3][0] = 1; } // T22: D0 -> 0RB
  int worst = -1000000; long long turns = 0; int hist[64] = {0}; char ex[200] = "";
  for (int tr = 0; tr < trials; tr++){
    int n = 1 + rnd() % maxn, base = SZ/2;
    memset(tape + base - 4000, 0, 8000);
    int structured = rnd() & 1;
    for (int i = 0; i < n; ) {
      int b = rnd() & 1, k = 1;
      if (structured) while ((rnd() % 10) < 7) k++;
      for (int j = 0; j < k && i < n; j++, i++) tape[base + i] = structured ? b : (rnd() & 1);
    }
    int pos = base + rnd() % (n + 1), q = rnd() % 4, seenD = 0;
    int bar = -1, end0 = 0, inphase = 0;
    for (long t = 0; t < 200000; t++){
      int s = tape[pos];
      if (q == 0 && s == 1) break;
      if (q == 0 && seenD) {
        seenD = 0;
        int b = -1; for (int i = pos - 2; i > base - 3900; i--) if (tape[i] && tape[i+1]) { b = i; break; }
        if (b < 0) { inphase = 0; break; }   // Q
        if (b != bar) { bar = b; int e = base + 3900; while (e > pos && !tape[e-1]) e--; end0 = e; }
        inphase = 1;
      }
      if (inphase && q == 1 && s == 0 && tape[pos - 1] == 0) {
        int d = pos - end0; if (d > worst) worst = d;
        turns++; int bb = d + 32; if (bb < 0) bb = 0; if (bb > 63) bb = 63; hist[bb]++;
      }
      if (q == 3) seenD = 1;
      tape[pos] = W[q][s]; pos += Dd[q][s]; q = Q[q][s];
      if (pos > base + 3800 || pos < base - 3800) break;
    }
  }
  printf("turns %lld, max (turn cell - phase end) %d\n", turns, worst);
  for (int b = 24; b < 64; b++) if (hist[b]) printf("  %d: %d\n", b - 32, hist[b]);
}
