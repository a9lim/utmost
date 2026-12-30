// ftab SPEC LU LV SIDE CAP: f(u,q,s,v) = number of E\N visits (C on right blank, left not ending 111)
// before halt, D on right blank, B on left blank, or C on right blank after 111. Count distinct rows
// (SIDE 0: rows u of length LU, columns (q,s,v), |v| = LV) or distinct columns (SIDE 1: rows v).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int Wr[4][2], Dm[4][2], Q[4][2], H[4][2];
static void parse(const char *s) { int q = 0, k = 0; for (const char *p = s; *p;) { if (*p == '_') { q++; k = 0; p++; continue; } if (p[0] == '-') H[q][k] = 1; else { H[q][k] = 0; Wr[q][k] = p[0] - '0'; Dm[q][k] = p[1] == 'L' ? -1 : 1; Q[q][k] = p[2] - 'A'; } k++; p += 3; } }
#define TL 8192
static unsigned char tape[TL];
static long CAP; static long capped;
static int f(int LU, unsigned u, int q, int s, int LV, unsigned v) {
  memset(tape, 0, TL); int base = TL / 2;
  for (int i = 0; i < LU; i++) tape[base - LU + i] = (u >> (LU - 1 - i)) & 1;  // u read far-left to head: MSB first
  tape[base] = s; for (int i = 0; i < LV; i++) tape[base + 1 + i] = (v >> i) & 1; // v: LSB next to head
  int pos = base, lo = base - LU, hi = base + LV, cnt = 0;
  // track the extent of nonblank cells
  int mn = TL, mx = -1; for (int i = lo; i <= hi; i++) if (tape[i]) { if (i < mn) mn = i; if (i > mx) mx = i; }
  for (long t = 0; t < CAP; t++) {
    int x = tape[pos];
    int rb = (mx < pos + 1) && !(x && 0); // right blank: no nonblank cell right of pos
    rb = mx <= pos; int lb = mn >= pos;
    if (x == 0 && rb && q == 3) return cnt;
    if (x == 0 && lb && q == 1) return cnt;
    if (x == 0 && rb && q == 2) { if (tape[pos-1] && tape[pos-2] && tape[pos-3]) return cnt; cnt++; }
    if (H[q][x]) return cnt;
    tape[pos] = Wr[q][x];
    if (Wr[q][x]) { if (pos < mn) mn = pos; if (pos > mx) mx = pos; }
    else { if (pos == mn) { while (mn <= mx && !tape[mn]) mn++; if (mn > mx) { mn = TL; mx = -1; } } else if (pos == mx) { while (mx >= mn && !tape[mx]) mx--; if (mx < mn) { mn = TL; mx = -1; } } }
    pos += Dm[q][x]; q = Q[q][x];
    if (pos < 2 || pos > TL - 3) { capped++; return 99; }
  }
  capped++; return 99;
}
int main(int argc, char **argv) {
  parse(argv[1]); int LU = atoi(argv[2]), LV = atoi(argv[3]), side = atoi(argv[4]); CAP = atol(argv[5]);
  int NR = side == 0 ? (1 << LU) : (1 << LV), NC = (side == 0 ? (1 << LV) : (1 << LU)) * 8;
  unsigned char *row = malloc((size_t)NR * NC);
  int hist[100] = {0};
  for (int r = 0; r < NR; r++) for (int c = 0; c < NC; c++) {
    int qs = c % 8, o = c / 8; int q = qs / 2, s = qs % 2;
    int val = side == 0 ? f(LU, r, q, s, LV, o) : f(LU, o, q, s, LV, r);
    row[(size_t)r * NC + c] = val; hist[val]++;
  }
  // distinct rows
  int *cls = malloc(NR * sizeof(int)); int nd = 0; int *rep = malloc(NR * sizeof(int));
  for (int r = 0; r < NR; r++) { int k; for (k = 0; k < nd; k++) if (!memcmp(row + (size_t)r * NC, row + (size_t)rep[k] * NC, NC)) break; if (k == nd) rep[nd++] = r; cls[r] = k; }
  if (argc > 6) { FILE *fo = fopen(argv[6], "wb"); fwrite(row, 1, (size_t)NR * NC, fo); fclose(fo); }
  printf("side %d LU %d LV %d: %d distinct rows; capped %ld; values:", side, LU, LV, nd, capped);
  for (int i = 0; i < 100; i++) if (hist[i]) printf(" %d:%d", i, hist[i]); printf("\n");
  return 0;
}
