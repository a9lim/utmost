// ext SPEC L NS CAP [print]: random starts (NS>0) or exhaustive (NS=0) of span L; count C-at-right-frontier
// visits (extensions) per run; classify run end: halt, Rglide (D on right blank), Lglide (B on left blank), cap.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int W[4][2], Dm[4][2], Q[4][2], H[4][2];
static void parse(const char *s) { int q = 0, k = 0; for (const char *p = s; *p;) { if (*p == '_') { q++; k = 0; p++; continue; } if (p[0] == '-') H[q][k] = 1; else { H[q][k] = 0; W[q][k] = p[0] - '0'; Dm[q][k] = p[1] == 'L' ? -1 : 1; Q[q][k] = p[2] - 'A'; } k++; p += 3; } }
#define TL 200000
static unsigned char tape[TL];
static long hist[5][64];
static void show(int lo, int hi, int pos, int q) { for (int i = lo; i <= hi; i++) { if (i == pos) printf("%c[%d]", 'A' + q, tape[i]); else printf("%d", tape[i]); } }
int main(int argc, char **argv) {
  parse(argv[1]); int L = atoi(argv[2]); long NS = atol(argv[3]); long cap = atol(argv[4]); int pr = argc > 5 ? atoi(argv[5]) : 0;
  unsigned long long rs = 88172645463325252ULL; int m = 4;
  long total = NS ? NS : (1L << L) * L * m; int shown = 0;
  for (long it = 0; it < total; it++) {
    unsigned char cells[256]; int h, q0;
    if (NS) { for (int i = 0; i < L; i++) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; cells[i] = (rs >> 11) & 1; } rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; h = (rs >> 3) % L; q0 = (rs >> 20) % m; }
    else { long w = it / (L * m); h = (it / m) % L; q0 = it % m; for (int i = 0; i < L; i++) cells[i] = (w >> i) & 1; }
    memset(tape, 0, TL); int base = TL / 2; for (int i = 0; i < L; i++) tape[base + i] = cells[i];
    int lo = base, hi = base + L - 1; // bounds of touched region (cells outside are blank)
    int pos = base + h, q = q0, nev = 0, res = 3; long t; int evlo[64], evhi[64]; char evs[8][4096];
    for (t = 0; t < cap; t++) {
      int s = tape[pos];
      if (pos > hi) hi = pos; if (pos < lo) lo = pos;
      // right blank: all cells > pos blank
      int rb = 1; for (int i = pos + 1; i <= hi; i++) if (tape[i]) { rb = 0; break; }
      if (s == 0 && rb && q == 3) { res = 1; break; }
      int lb = 1; for (int i = lo; i < pos; i++) if (tape[i]) { lb = 0; break; }
      if (s == 0 && lb && q == 1) { res = 2; break; }
      if (s == 0 && rb && q == 2 && tape[pos-1] && tape[pos-2] && tape[pos-3]) { res = 4; break; }
      if (s == 0 && rb && q == 2) { if (nev < 8 && pr) { char *d = evs[nev]; int k = 0; int a = lo, b = hi; for (int i = a; i <= b && k < 4000; i++) { if (i == pos) k += sprintf(d + k, "C[0]"); else d[k++] = '0' + tape[i]; } d[k] = 0; } nev++; }
      if (H[q][s]) { res = 0; break; }
      tape[pos] = W[q][s]; pos += Dm[q][s]; q = Q[q][s];
      if (pos < 2 || pos > TL - 3) { res = 3; break; }
    }
    if (nev > 63) nev = 63; hist[res][nev]++;
    if (pr && nev >= pr && shown < 12) { shown++;
      printf("%c:", 'A' + q0); for (int i = 0; i < L; i++) { if (i == h) printf("[%d]", cells[i]); else printf("%d", cells[i]); }
      printf("  %s t=%ld ev=%d\n", res == 0 ? "halt" : res == 1 ? "Rglide" : res == 2 ? "Lglide" : res == 4 ? "Rcyc" : "cap", t, nev);
      for (int e = 0; e < nev && e < 8; e++) printf("    %s\n", evs[e]);
    }
  }
  const char *nm[5] = {"halt", "Rglide", "Lglide", "cap", "Rcyc"};
  for (int r = 0; r < 5; r++) { printf("%s:", nm[r]); for (int k = 0; k < 64; k++) if (hist[r][k]) printf(" %d:%ld", k, hist[r][k]); printf("\n"); }
  return 0;
}
