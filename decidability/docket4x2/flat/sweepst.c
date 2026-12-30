// sweepst SPEC L NS CAP: for each extension after the first, print the tape window at the start of the
// right sweep that reached it (the last C reading 1 arrived from the left-moving side, or the last
// left-to-right reversal), from 6 cells left of the turn to the right end; dedup.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int Wr[4][2], Dm[4][2], Q[4][2], H[4][2];
static void parse(const char *s) { int q = 0, k = 0; for (const char *p = s; *p;) { if (*p == '_') { q++; k = 0; p++; continue; } if (p[0] == '-') H[q][k] = 1; else { H[q][k] = 0; Wr[q][k] = p[0] - '0'; Dm[q][k] = p[1] == 'L' ? -1 : 1; Q[q][k] = p[2] - 'A'; } k++; p += 3; } }
#define TL 200000
static unsigned char tape[TL], snap[TL];
#define HS (1<<22)
static unsigned long long hs[HS];
static int seen(unsigned long long h) { unsigned long long k = h % HS; while (hs[k]) { if (hs[k] == h) return 1; k = (k + 1) % HS; } hs[k] = h; return 0; }
int main(int argc, char **argv) {
  parse(argv[1]); int L = atoi(argv[2]); long NS = atol(argv[3]); long cap = atol(argv[4]); int W = argc > 5 ? atoi(argv[5]) : 6;
  unsigned long long rs = 88172645463325252ULL;
  for (long it = 0; it < NS; it++) {
    memset(tape, 0, TL); int base = TL / 2; rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; int len = 1 + (int)((rs >> 5) % L);
    for (int i = 0; i < len; i++) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; tape[base + i] = (rs >> 11) & 1; }
    int lo = base, hi = base + len; int pos = base + len, q = 2, nev = 0, pdir = 1; long t;
    int tpos = -1, tlo = 0, thi = 0;  // snapshot at the last left->right reversal
    for (t = 0; t < cap; t++) {
      int s = tape[pos]; if (pos > hi) hi = pos; if (pos < lo) lo = pos;
      int rb = 1; for (int i = pos + 1; i <= hi; i++) if (tape[i]) { rb = 0; break; }
      if (s == 0 && rb && q == 3) break;
      int lb = 1; for (int i = lo; i < pos; i++) if (tape[i]) { lb = 0; break; }
      if (s == 0 && lb && q == 1) break;
      if (s == 0 && rb && q == 2 && tape[pos-1] && tape[pos-2] && tape[pos-3]) break;
      if (s == 0 && rb && q == 2) {
        nev++;
        if (nev >= 2 && tpos >= 0) {
          char buf[8192]; int k = 0; unsigned long long hh = 1469598103934665603ULL ^ nev;
          int a = tpos - W; if (a < tlo) a = tlo;
          for (int i = a; i <= thi; i++) { if (i == tpos) { buf[k++] = '['; buf[k++] = '0' + snap[i]; buf[k++] = ']'; } else buf[k++] = '0' + snap[i]; hh = (hh ^ (snap[i] + (i == tpos) * 7)) * 1099511628211ULL; }
          buf[k] = 0; if (!seen(hh)) printf("%d %s\n", nev, buf);
        }
      }
      if (H[q][s]) break;
      int d = Dm[q][s];
      if (d == 1 && pdir == -1) { tpos = pos; tlo = lo; thi = hi; memcpy(snap + lo, tape + lo, hi - lo + 1); }
      pdir = d; tape[pos] = Wr[q][s]; pos += d; q = Q[q][s];
    }
  }
  return 0;
}
