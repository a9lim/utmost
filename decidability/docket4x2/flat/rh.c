// rh SPEC L NS CAP K: at every true right turn (C reads 1 after B) after the K-th extension, print the right half
// (cells right of the head up to the right end), deduplicated by a hash set; also the left window of 6.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int Wr[4][2], Dm[4][2], Q[4][2], H[4][2];
static void parse(const char *s) { int q = 0, k = 0; for (const char *p = s; *p;) { if (*p == '_') { q++; k = 0; p++; continue; } if (p[0] == '-') H[q][k] = 1; else { H[q][k] = 0; Wr[q][k] = p[0] - '0'; Dm[q][k] = p[1] == 'L' ? -1 : 1; Q[q][k] = p[2] - 'A'; } k++; p += 3; } }
#define TL 200000
static unsigned char tape[TL];
#define HS (1<<22)
static unsigned long long hs[HS];
static int seen(unsigned long long h) { unsigned long long k = h % HS; while (hs[k]) { if (hs[k] == h) return 1; k = (k + 1) % HS; } hs[k] = h; return 0; }
int main(int argc, char **argv) {
  parse(argv[1]); int L = atoi(argv[2]); long NS = atol(argv[3]); long cap = atol(argv[4]); int K = atoi(argv[5]);
  unsigned long long rs = 88172645463325252ULL; int m = 4;
  long total = NS ? NS : (1L << L) * L * m;
  for (long it = 0; it < total; it++) {
    unsigned char cells[256]; int h, q0;
    if (NS) { for (int i = 0; i < L; i++) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; cells[i] = (rs >> 11) & 1; } rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; h = (rs >> 3) % L; q0 = (rs >> 20) % m; }
    else { long w = it / (L * m); h = (it / m) % L; q0 = it % m; for (int i = 0; i < L; i++) cells[i] = (w >> i) & 1; }
    memset(tape, 0, TL); int base = TL / 2; for (int i = 0; i < L; i++) tape[base + i] = cells[i];
    int lo = base, hi = base + L - 1; int pos = base + h, q = q0, nev = 0, pq = -1; long t;
    for (t = 0; t < cap; t++) {
      int s = tape[pos]; if (pos > hi) hi = pos; if (pos < lo) lo = pos;
      int rb = 1; for (int i = pos + 1; i <= hi; i++) if (tape[i]) { rb = 0; break; }
      if (s == 0 && rb && q == 3) break;
      int lb = 1; for (int i = lo; i < pos; i++) if (tape[i]) { lb = 0; break; }
      if (s == 0 && lb && q == 1) break;
      if (s == 0 && rb && q == 2 && tape[pos-1] && tape[pos-2] && tape[pos-3]) break;
      if (s == 0 && rb && q == 2) nev++;
      if (nev >= K && q == 2 && s == 1 && pq == 1) {
        int e = hi; while (e > pos && !tape[e]) e--;
        unsigned long long hh = 1469598103934665603ULL; char buf[4096]; int k = 0;
        for (int i = pos + 1; i <= e && k < 4000; i++) { buf[k++] = '0' + tape[i]; hh = (hh ^ tape[i]) * 1099511628211ULL; hh = hh * 31 + 7; }
        buf[k] = 0; hh ^= (unsigned long long)k * 0x9E3779B97F4A7C15ULL; if (!hh) hh = 1;
        if (!seen(hh)) printf("%s\n", buf);
      }
      if (H[q][s]) break;
      pq = q; tape[pos] = Wr[q][s]; pos += Dm[q][s]; q = Q[q][s];
    }
  }
  return 0;
}
