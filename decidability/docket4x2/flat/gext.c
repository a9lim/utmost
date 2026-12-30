// gext SPEC LMAX: for every left half l (length <= LMAX) with C[0] at the right end, count extensions (this one
// included) until halt / glider / cycler; print histogram and the left halves reaching the max, by suffix.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int Wr[4][2], Dm[4][2], Q[4][2], H[4][2];
static void parse(const char *s) { int q = 0, k = 0; for (const char *p = s; *p;) { if (*p == '_') { q++; k = 0; p++; continue; } if (p[0] == '-') H[q][k] = 1; else { H[q][k] = 0; Wr[q][k] = p[0] - '0'; Dm[q][k] = p[1] == 'L' ? -1 : 1; Q[q][k] = p[2] - 'A'; } k++; p += 3; } }
#define TL 400000
static unsigned char tape[TL];
int run(int L, long w, long cap, int *res) {
  memset(tape + TL/2 - 3000, 0, 6000);
  int base = TL / 2; for (int i = 0; i < L; i++) tape[base - L + i] = (w >> i) & 1;
  int lo = base - L, hi = base, pos = base, q = 2, nev = 0; long t; *res = 3;
  for (t = 0; t < cap; t++) {
    int s = tape[pos]; if (pos > hi) hi = pos; if (pos < lo) lo = pos;
    int rb = 1; for (int i = pos + 1; i <= hi; i++) if (tape[i]) { rb = 0; break; }
    if (s == 0 && rb && q == 3) { *res = 1; break; }
    int lb = 1; for (int i = lo; i < pos; i++) if (tape[i]) { lb = 0; break; }
    if (s == 0 && lb && q == 1) { *res = 2; break; }
    if (s == 0 && rb && q == 2 && tape[pos-1] && tape[pos-2] && tape[pos-3]) { *res = 4; break; }
    if (s == 0 && rb && q == 2) nev++;
    if (H[q][s]) { *res = 0; break; }
    tape[pos] = Wr[q][s]; pos += Dm[q][s]; q = Q[q][s];
  }
  return nev;
}
int main(int argc, char **argv) {
  parse(argv[1]); int LM = atoi(argv[2]); int pmin = argc > 3 ? atoi(argv[3]) : 99;
  long hist[8][64] = {{0}};
  for (int L = 0; L <= LM; L++) for (long w = 0; w < (1L << L); w++) {
    if (L > 0 && !((w >> 0) & 1) && 0) continue;
    int res; int n = run(L, w, 1000000, &res); if (n > 63) n = 63; hist[res][n]++;
    if (n >= pmin) { for (int i = 0; i < L; i++) putchar('0' + ((w >> i) & 1)); printf("C[0] -> %d (%d)\n", n, res); }
  }
  const char *nm[5] = {"halt", "Rglide", "Lglide", "cap", "Rcyc"};
  for (int r = 0; r < 5; r++) { printf("%s:", nm[r]); for (int k = 0; k < 64; k++) if (hist[r][k]) printf(" %d:%ld", k, hist[r][k]); printf("\n"); }
}
