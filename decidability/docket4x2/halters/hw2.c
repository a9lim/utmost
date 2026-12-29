// hw.c: worst halting time over every start of span L (all words of L cells,
// every head cell, every state), and the starts that don't halt within CAP.
// usage: hw SPEC L CAP [mode]
//   mode 0: exhaustive over words of length L
//   mode 1: random words of length L, N samples (argv[5])
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

static int W[4][2], Dm[4][2], Q[4][2], H[4][2];
static int m;

static void parse(const char *s) {
  int q = 0, k = 0;
  const char *p = s;
  while (*p) {
    if (*p == '_') { q++; k = 0; p++; continue; }
    if (p[0] == '-') { H[q][k] = 1; }
    else { H[q][k] = 0; W[q][k] = p[0] - '0'; Dm[q][k] = p[1] == 'L' ? -1 : 1; Q[q][k] = p[2] - 'A'; }
    k++; p += 3;
  }
  m = q + 1;
}

#define TL (1 << 16)
static unsigned char tape[TL];

// returns steps to halt, or -1; also max excursion
static long run(int q, int pos, long cap, int lo0, int hi0, int *exc) {
  int lo = pos, hi = pos;
  for (long t = 0; t < cap; t++) {
    int s = tape[pos];
    if (H[q][s]) { *exc = (lo0 - lo > hi - hi0 ? lo0 - lo : hi - hi0); return t + 1; }
    tape[pos] = W[q][s];
    pos += Dm[q][s];
    q = Q[q][s];
    if (pos < lo) lo = pos;
    if (pos > hi) hi = pos;
    if (pos <= 0 || pos >= TL - 1) { *exc = 99999; return -2; }
  }
  *exc = (lo0 - lo > hi - hi0 ? lo0 - lo : hi - hi0);
  return -1;
}

int main(int argc, char **argv) {
  parse(argv[1]);
  int L = atoi(argv[2]);
  long cap = atol(argv[3]);
  int mode = argc > 4 ? atoi(argv[4]) : 0;
  long N = argc > 5 ? atol(argv[5]) : 0;
  int base = TL / 2;
  long worst = 0, nopen = 0; int wexc = 0, mexc = 0; char mdesc[256] = "";
  char wdesc[256] = "";
  uint64_t rng = 88172645463325252ULL;
  long total = mode == 0 ? (1L << L) : N;
  for (long w = 0; w < total; w++) {
    uint64_t bits;
    if (mode == 0) bits = w;
    else { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; bits = rng; }
    for (int h = 0; h < L; h++) for (int q = 0; q < m; q++) {
      memset(tape + base - 4 * L - 2000, 0, 8 * L + 4000);
      for (int i = 0; i < L; i++) tape[base + i] = (bits >> i) & 1;
      int exc;
      long r = run(q, base + h, cap, base, base + L - 1, &exc);
      // clear touched area lazily: we memset a window; runs that wander far need full clear
      if (r < 0) {
        nopen++;
        if (nopen <= 10) {
          printf("open %c:", 'A' + q);
          for (int i = 0; i < L; i++) { if (i == h) printf("[%d]", (int)((bits >> i) & 1)); else printf("%d", (int)((bits >> i) & 1)); }
          printf("  (%ld)\n", r);
        }
        memset(tape, 0, TL);
      } else {
        if (exc > 2000) memset(tape, 0, TL);
        if (exc > mexc) { mexc = exc; char *d = mdesc; d += sprintf(d, "%c:", (char)(65 + q)); for (int i = 0; i < L; i++) { if (i == h) d += sprintf(d, "[%d]", (int)((bits >> i) & 1)); else d += sprintf(d, "%d", (int)((bits >> i) & 1)); } }
        if (r > worst) {
          worst = r; wexc = exc;
          char *d = wdesc; d += sprintf(d, "%c:", 'A' + q);
          for (int i = 0; i < L; i++) { if (i == h) d += sprintf(d, "[%d]", (int)((bits >> i) & 1)); else d += sprintf(d, "%d", (int)((bits >> i) & 1)); }
        }
      }
    }
  }
  printf("L=%d worst=%ld exc=%d  %s  open=%ld  maxexc=%d %s\n", L, worst, wexc, wdesc, nopen, mexc, mdesc);
  return 0;
}
