// ftab2 SPEC EVTCFILE SIDE(R|L|LR) LU LV CAP: f(u,q,s,v) = number of E\N visits before halting or entering N
// (N = the evtc patterns, matched exactly on the tape). Prints the number of distinct rows (left halves of
// length LU, columns (q,s,v) with |v| = LV) and distinct columns (right halves of length LV).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int Wr[4][2], Dm[4][2], Q[4][2], H[4][2];
static void parse(const char *s) { int q = 0, k = 0; for (const char *p = s; *p;) { if (*p == '_') { q++; k = 0; p++; continue; } if (p[0] == '-') H[q][k] = 1; else { H[q][k] = 0; Wr[q][k] = p[0] - '0'; Dm[q][k] = p[1] == 'L' ? -1 : 1; Q[q][k] = p[2] - 'A'; } k++; p += 3; } }
typedef struct { int q, lfree, x, rfree, lu, lv; char u[64], v[64]; } Pat;
static Pat P[256]; static int NP;
static void loadp(const char *f) {
  FILE *fp = fopen(f, "r"); char line[512];
  while (fgets(line, sizeof line, fp)) {
    char *s = line; if (s[0] < 'A' || s[0] > 'D') continue;
    Pat *p = &P[NP]; memset(p, 0, sizeof *p); p->q = s[0] - 'A'; s += 2;
    if (s[0] == '.' && s[1] == '*') { p->lfree = 1; s += 2; }
    while (*s == '0' || *s == '1') p->u[p->lu++] = *s++ - '0';
    s++; p->x = *s - '0'; s += 2;
    while (*s == '0' || *s == '1') p->v[p->lv++] = *s++ - '0';
    if (s[0] == '.' && s[1] == '*') p->rfree = 1;
    NP++;
  }
  fclose(fp);
}
#define TL 16384
static unsigned char tape[TL]; static int mn, mx; static int vlo = 0, vhi = TL - 1;
static int inN(int q, int pos) {
  for (int i = 0; i < NP; i++) {
    Pat *p = &P[i]; if (p->q != q || tape[pos] != p->x) continue;
    int ok = 1;
    for (int k = 0; k < p->lu && ok; k++) if (tape[pos - p->lu + k] != p->u[k]) ok = 0;
    if (!ok) continue;
    if (!p->lfree) { if (mn <= mx && mn < pos - p->lu) { int any = 0; for (int c = mn; c < pos - p->lu; c++) if (tape[c]) { any = 1; break; } if (any) continue; } }
    for (int k = 0; k < p->lv && ok; k++) if (tape[pos + 1 + k] != p->v[k]) ok = 0;
    if (!ok) continue;
    if (!p->rfree) { if (mn <= mx && mx > pos + p->lv) { int any = 0; for (int c = pos + p->lv + 1; c <= mx; c++) if (tape[c]) { any = 1; break; } if (any) continue; } }
    return 1;
  }
  return 0;
}
static long CAP, capped; static int SR, SL;
static int f(int LU, unsigned u, int q, int s, int LV, unsigned v) {
  memset(tape + vlo, 0, vhi - vlo + 1); int base = TL / 2; vlo = base - LU; vhi = base + LV;
  for (int i = 0; i < LU; i++) tape[base - LU + i] = (u >> (LU - 1 - i)) & 1;
  tape[base] = s; for (int i = 0; i < LV; i++) tape[base + 1 + i] = (v >> i) & 1;
  int pos = base, cnt = 0; mn = TL; mx = -1;
  for (int i = base - LU; i <= base + LV; i++) if (tape[i]) { if (i < mn) mn = i; if (i > mx) mx = i; }
  for (long t = 0; t < CAP; t++) {
    int x = tape[pos];
    if (inN(q, pos)) return cnt;
    if (x == 0 && ((SR && mx <= pos) || (SL && mn >= pos))) cnt++;
    if (H[q][x]) return cnt;
    tape[pos] = Wr[q][x];
    if (Wr[q][x]) { if (pos < mn) mn = pos; if (pos > mx) mx = pos; }
    else if (pos == mn || pos == mx) { mn = TL; mx = -1; for (int i = vlo; i <= vhi; i++) if (tape[i]) { if (i < mn) mn = i; mx = i; } }
    pos += Dm[q][x]; q = Q[q][x]; if (pos < vlo) vlo = pos; if (pos > vhi) vhi = pos;
    if (pos < 70 || pos > TL - 70) { capped++; return 99; }
  }
  capped++; return 99;
}
static int distinct(unsigned char *m, int NR, int NC) {
  int *rep = malloc(NR * sizeof(int)); int nd = 0;
  for (int r = 0; r < NR; r++) { int k; for (k = 0; k < nd; k++) if (!memcmp(m + (size_t)r * NC, m + (size_t)rep[k] * NC, NC)) break; if (k == nd) rep[nd++] = r; }
  free(rep); return nd;
}
int main(int argc, char **argv) {
  parse(argv[1]); loadp(argv[2]); SR = strchr(argv[3], 'R') != 0; SL = strchr(argv[3], 'L') != 0;
  int LU = atoi(argv[4]), LV = atoi(argv[5]); CAP = atol(argv[6]);
  int NU = 1 << LU, NV = 1 << LV;
  unsigned char *rows = malloc((size_t)NU * NV * 8), *cols = malloc((size_t)NU * NV * 8);
  int mxv = 0;
  for (unsigned u = 0; u < (unsigned)NU; u++) for (unsigned v = 0; v < (unsigned)NV; v++) for (int qs = 0; qs < 8; qs++) {
    int val = f(LU, u, qs / 2, qs % 2, LV, v); if (val != 99 && val > mxv) mxv = val;
    rows[((size_t)u * NV + v) * 8 + qs] = val; cols[((size_t)v * NU + u) * 8 + qs] = val;
  }
  printf("LU %d LV %d: rows %d cols %d max %d capped %ld\n", LU, LV, distinct(rows, NU, NV * 8), distinct(cols, NV, NU * 8), mxv, capped);
  return 0;
}
