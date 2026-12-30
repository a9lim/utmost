// climb SPEC L ITERS SEED: hill-climb over start configs (word of L cells, head, state) to maximize right-frontier
// C visits (extensions, excluding the 111 cycler) before halt / glider / cycler / cap. Prints improvements.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int Wr[4][2], Dm[4][2], Q[4][2], H[4][2];
static void parse(const char *s) { int q = 0, k = 0; for (const char *p = s; *p;) { if (*p == '_') { q++; k = 0; p++; continue; } if (p[0] == '-') H[q][k] = 1; else { H[q][k] = 0; Wr[q][k] = p[0] - '0'; Dm[q][k] = p[1] == 'L' ? -1 : 1; Q[q][k] = p[2] - 'A'; } k++; p += 3; } }
#define TL 400000
static unsigned char tape[TL];
static int CYC = 1;
int run(unsigned char *cells, int L, int h, int q0, long cap, int *res) {
  int base = TL / 2; memset(tape + base - 20000, 0, 40000 + L);
  for (int i = 0; i < L; i++) tape[base + i] = cells[i];
  int lo = base, hi = base + L - 1, pos = base + h, q = q0, nev = 0; long t; *res = 3;
  // track rightmost nonzero and leftmost nonzero cheaply
  for (t = 0; t < cap; t++) {
    int s = tape[pos]; if (pos > hi) hi = pos; if (pos < lo) lo = pos;
    if (pos < base - 19000 || pos > base + 19000 + L) { *res = 3; break; }
    if (s == 0 && (q == 3 || q == 2) && pos >= hi - 0) {
      int rb = 1; for (int i = pos + 1; i <= hi; i++) if (tape[i]) { rb = 0; break; }
      if (rb && q == 3) { *res = 1; break; }
      if (rb && q == 2) { if (CYC && tape[pos-1] && tape[pos-2] && tape[pos-3]) { *res = 4; break; } nev++; }
    } else if (s == 0 && (q == 3 || q == 2)) {
      int rb = 1; for (int i = pos + 1; i <= hi; i++) if (tape[i]) { rb = 0; break; }
      if (rb && q == 3) { *res = 1; break; }
      if (rb && q == 2) { if (CYC && tape[pos-1] && tape[pos-2] && tape[pos-3]) { *res = 4; break; } nev++; }
    }
    if (s == 0 && q == 1 && pos <= lo) { int lb = 1; for (int i = lo; i < pos; i++) if (tape[i]) { lb = 0; break; } if (lb) { *res = 2; break; } }
    if (H[q][s]) { *res = 0; break; }
    tape[pos] = Wr[q][s]; pos += Dm[q][s]; q = Q[q][s];
  }
  return nev;
}
int main(int argc, char **argv) {
  parse(argv[1]); int L = atoi(argv[2]); long IT = atol(argv[3]); srand(atoi(argv[4]));
  unsigned char c[1024], b[1024]; int h, q, bh, bq, best = -1, res;
  for (int i = 0; i < L; i++) c[i] = rand() & 1; h = rand() % L; q = rand() % 4;
  memcpy(b, c, L); bh = h; bq = q;
  for (long it = 0; it < IT; it++) {
    memcpy(c, b, L); h = bh; q = bq;
    int k = 1 + rand() % 3; for (int j = 0; j < k; j++) { int r = rand() % 10; if (r < 8) c[rand() % L] ^= 1; else if (r == 8) h = rand() % L; else q = rand() % 4; }
    int n = run(c, L, h, q, 2000000, &res);
    if (res == 3) continue;
    if (n >= best) { if (n > best) { printf("%ld: %d ext (res %d) %c:", it, n, res, 'A' + q); for (int i = 0; i < L; i++) { if (i == h) printf("[%d]", c[i]); else printf("%d", c[i]); } printf("\n"); fflush(stdout); } best = n; memcpy(b, c, L); bh = h; bq = q; }
  }
  return 0;
}
