// epoch SPEC L NS CAP K: after the K-th extension, print (dedup) the epoch region: cells from the leftmost cell
// visited since that extension to the right end, head marked; also its first cell is the boundary.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int Wr[4][2], Dm[4][2], Q[4][2], H[4][2];
static void parse(const char *s) { int q = 0, k = 0; for (const char *p = s; *p;) { if (*p == '_') { q++; k = 0; p++; continue; } if (p[0] == '-') H[q][k] = 1; else { H[q][k] = 0; Wr[q][k] = p[0] - '0'; Dm[q][k] = p[1] == 'L' ? -1 : 1; Q[q][k] = p[2] - 'A'; } k++; p += 3; } }
#define TL 200000
static unsigned char tape[TL];
#define HS (1<<24)
static unsigned long long hs[HS]; static long nseen;
static int seen(unsigned long long h) { unsigned long long k = h % HS; while (hs[k]) { if (hs[k] == h) return 1; k = (k + 1) % HS; } hs[k] = h; nseen++; return 0; }
int main(int argc, char **argv) {
  parse(argv[1]); int L = atoi(argv[2]); long NS = atol(argv[3]); long cap = atol(argv[4]); int K = atoi(argv[5]); int pr = argc > 6;
  unsigned long long rs = 88172645463325252ULL; int m = 4;
  long total = NS ? NS : (1L << L) * L * m;
  for (long it = 0; it < total; it++) {
    unsigned char cells[256]; int h, q0;
    if (NS) { for (int i = 0; i < L; i++) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; cells[i] = (rs >> 11) & 1; } rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; h = (rs >> 3) % L; q0 = (rs >> 20) % m; }
    else { long w = it / (L * m); h = (it / m) % L; q0 = it % m; for (int i = 0; i < L; i++) cells[i] = (w >> i) & 1; }
    memset(tape, 0, TL); int base = TL / 2; for (int i = 0; i < L; i++) tape[base + i] = cells[i];
    int lo = base, hi = base + L - 1; int pos = base + h, q = q0, nev = 0; long t; int elo = 0;
    for (t = 0; t < cap; t++) {
      int s = tape[pos]; if (pos > hi) hi = pos; if (pos < lo) lo = pos;
      int rb = 1; for (int i = pos + 1; i <= hi; i++) if (tape[i]) { rb = 0; break; }
      if (s == 0 && rb && q == 3) break;
      int lb = 1; for (int i = lo; i < pos; i++) if (tape[i]) { lb = 0; break; }
      if (s == 0 && lb && q == 1) break;
      if (s == 0 && rb && q == 2 && tape[pos-1] && tape[pos-2] && tape[pos-3]) break;
      if (s == 0 && rb && q == 2) { nev++; if (nev == K) elo = pos; }
      if (nev >= K) {
        if (pos < elo) elo = pos;
        int e = hi; while (e > pos && !tape[e]) e--;
        char buf[4096]; int k = 0; unsigned long long hh = 1469598103934665603ULL ^ (q * 77 + nev * 1000);
        for (int i = elo; i <= e && k < 4000; i++) { if (i == pos) { k += sprintf(buf + k, "%c[%d]", 'A' + q, tape[i]); hh = (hh ^ (100 + q)) * 1099511628211ULL; } else buf[k++] = '0' + tape[i]; hh = (hh ^ tape[i]) * 1099511628211ULL; }
        buf[k] = 0; if (!hh) hh = 1;
        if (!seen(hh) && pr) printf("%s\n", buf);
      }
      if (H[q][s]) break;
      tape[pos] = Wr[q][s]; pos += Dm[q][s]; q = Q[q][s];
    }
  }
  fprintf(stderr, "%ld distinct epoch regions\n", nseen);
  return 0;
}
