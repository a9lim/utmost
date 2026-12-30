/* nerode.c: side automata learned from the count of future frontier visits, for Utmost/Descent.lean.
 *
 *   nerode SPEC AFILE W CAP [out]
 *
 * AFILE (lean2a.py): closed set A (automata, N) and exempt set E. g(u, q, s, v) = how many times
 * the run from left half u, state q, head s, right half v is at a configuration of E outside N
 * before it halts or enters N (CAP steps at most; a run that does neither gets g = 99).
 * Half-tapes are words read from the far end, at most W cells, starting with 1 (or empty).
 * Rows: a left word's row is g over every (q, s, v) and its A class; a right word's likewise.
 * The automaton has a state per distinct row; it is closed when every word of length W has the
 * row of a shorter one. Then the class graph of the learned automata is checked as fprod does.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static int W_[4][2], Dm[4][2], Q[4][2], H[4][2];
static void parse(const char *s) { int q = 0, k = 0; for (const char *p = s; *p;) { if (*p == '_') { q++; k = 0; p++; continue; }
  if (p[0] == '-') H[q][k] = 1; else { H[q][k] = 0; W_[q][k] = p[0] - '0'; Dm[q][k] = p[1] == 'L' ? 0 : 1; Q[q][k] = p[2] - 'A'; } k++; p += 3; } }
static int kAL, kAR, *dAL, *dAR; static char *Nb, *Eb;
#define AID(a, q, s, b) ((((long)(a) * 4 + (q)) * 2 + (s)) * kAR + (b))
/* words: id -> (len, bits); bit i = cell i from the far end */
static int W, NW; static int *wlen; static uint32_t *wbits;
#define TL 4096
static unsigned char tape[TL];
static int classL_of(int lo, int pos) { int a = 0; for (int i = lo; i < pos; i++) a = dAL[2 * a + tape[i]]; return a; }
static int classR_of(int pos, int hi) { int b = 0; for (int i = hi; i > pos; i--) b = dAR[2 * b + tape[i]]; return b; }
static int g_of(int ul, uint32_t ub, int q, int s, int vl, uint32_t vb, long cap) {
  int base = TL / 2; int lo = base - ul, hi = base + vl;
  memset(tape + 64, 0, TL - 128);
  for (int i = 0; i < ul; i++) tape[lo + i] = (ub >> i) & 1;           /* far end first */
  tape[base] = s;
  for (int i = 0; i < vl; i++) tape[hi - i] = (vb >> i) & 1;           /* far end first, from the right */
  int pos = base, cnt = 0; int Llo = lo < pos ? lo : pos, Rhi = hi > pos ? hi : pos;
  for (long t = 0; t < cap; t++) {
    int x = tape[pos];
    /* support bounds */
    int a = classL_of(Llo, pos), b = classR_of(pos, Rhi);
    long ai = AID(a, q, x, b);
    if (Nb[ai] == '1') return cnt;
    if (Eb[ai] == '1') cnt++;
    if (H[q][x]) return cnt;
    tape[pos] = W_[q][x]; pos += Dm[q][x] ? 1 : -1; q = Q[q][x];
    if (pos < Llo) Llo = pos; if (pos > Rhi) Rhi = pos;
    if (pos < 80 || pos > TL - 80) return 98;
  }
  return 99;
}
int main(int argc, char **argv) {
  parse(argv[1]);
  FILE *f = fopen(argv[2], "r"); int m, n;
  if (fscanf(f, "%d %d %d %d", &m, &n, &kAL, &kAR) != 4) return 2;
  dAL = malloc(kAL * 2 * sizeof(int)); dAR = malloc(kAR * 2 * sizeof(int));
  for (int i = 0; i < kAL * 2; i++) if (fscanf(f, "%d", &dAL[i]) != 1) return 2;
  for (int i = 0; i < kAR * 2; i++) if (fscanf(f, "%d", &dAR[i]) != 1) return 2;
  long tot = (long)kAL * 8 * kAR; Nb = malloc(tot + 2); Eb = malloc(tot + 2);
  if (fscanf(f, "%s", Nb) != 1 || fscanf(f, "%s", Eb) != 1) return 2; fclose(f);
  W = atoi(argv[3]); long cap = atol(argv[4]);
  /* words: empty, then words of length 1..W starting (far end) with 1 */
  NW = 1; for (int L = 1; L <= W; L++) NW += 1 << (L - 1);
  wlen = malloc(NW * sizeof(int)); wbits = malloc(NW * sizeof(uint32_t));
  int k = 0; wlen[k] = 0; wbits[k] = 0; k++;
  for (int L = 1; L <= W; L++) for (uint32_t r = 0; r < (1u << (L - 1)); r++) { wlen[k] = L; wbits[k] = 1 | (r << 1); k++; }
  fprintf(stderr, "%d words a side, %ld runs\n", NW, (long)NW * NW * 8);
  unsigned char *G = malloc((size_t)NW * NW * 8);
  long n99 = 0; int gmax = 0; int bu = 0, bv = 0, bq = 0, bs = 0;
  for (int u = 0; u < NW; u++) for (int v = 0; v < NW; v++) for (int q = 0; q < 4; q++) for (int s = 0; s < 2; s++) {
    int g = g_of(wlen[u], wbits[u], q, s, wlen[v], wbits[v], cap);
    G[((size_t)u * NW + v) * 8 + q * 2 + s] = g; if (g >= 98) n99++; else if (g > gmax) { gmax = g; bu = u; bv = v; bq = q; bs = s; } }
  fprintf(stderr, "g at most %d on finished runs, %ld unfinished; e.g. ", gmax, n99);
  for (int i = 0; i < wlen[bu]; i++) fprintf(stderr, "%d", (wbits[bu] >> i) & 1);
  fprintf(stderr, "%c[%d]", 'A' + bq, bs);
  for (int i = wlen[bv] - 1; i >= 0; i--) fprintf(stderr, "%d", (wbits[bv] >> i) & 1);
  fprintf(stderr, "\n");
  /* rows: left u -> (A class, G[u][*][*]); right v -> (A class, G[*][v][*]) */
  for (int side = 0; side < 2; side++) {
    int *cls = malloc(NW * sizeof(int)); int nc = 0; int *rep = malloc(NW * sizeof(int));
    unsigned char *row = malloc((size_t)NW * 8 + 4), *row2 = malloc((size_t)NW * 8 + 4);
    for (int u = 0; u < NW; u++) {
      /* A class of the word */
      int a = 0; for (int i = 0; i < wlen[u]; i++) a = (side == 0 ? dAL : dAR)[2 * a + ((wbits[u] >> i) & 1)];
      int found = -1;
      for (int c = 0; c < nc && found < 0; c++) {
        int r = rep[c]; int ar = 0; for (int i = 0; i < wlen[r]; i++) ar = (side == 0 ? dAL : dAR)[2 * ar + ((wbits[r] >> i) & 1)];
        if (ar != a) continue;
        int same = 1;
        for (int v = 0; v < NW && same; v++) for (int j = 0; j < 8; j++) {
          unsigned char x = side == 0 ? G[((size_t)u * NW + v) * 8 + j] : G[((size_t)v * NW + u) * 8 + j];
          unsigned char y = side == 0 ? G[((size_t)r * NW + v) * 8 + j] : G[((size_t)v * NW + r) * 8 + j];
          if (x != y) { same = 0; break; } }
        if (same) found = c;
      }
      if (found < 0) { found = nc; rep[nc++] = u; }
      cls[u] = found;
    }
    /* closure: rows of words of length W must have a representative shorter than W */
    int open = 0; for (int c = 0; c < nc; c++) if (wlen[rep[c]] == W) open++;
    printf("%s: %d states, %d first met at length %d (open)\n", side ? "right" : "left", nc, open, W);
    int byL[32] = {0}; for (int c = 0; c < nc; c++) byL[wlen[rep[c]]]++;
    printf("  new states by length:"); for (int L = 0; L <= W; L++) printf(" %d", byL[L]); printf("\n");
    free(cls); free(rep); free(row); free(row2);
  }
  return 0;
}
