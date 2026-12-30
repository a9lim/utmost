/* gcoll.c: collect the gliders among left visits.
   gcoll SPEC N0 N1 LANG W [MAXSTEPS [SAMPLES SEED BIAS]]
   With SAMPLES > 0, SAMPLES random words of each length N0..N1 (1s with probability
   BIAS percent, rejected until in LANG) in place of every word.
   For every word of N0..N1 cells (near cell first, last cell 1; LANG = all | no00 | no000)
   and every state entered by a left move, run the left visit (head on the near cell,
   everything nearer ignored: the visit ends when the head moves nearer). If it goes
   DEEP=400 cells past the word, take the state and the W cells behind the head each time
   the head first reaches a new cell, until a (state, window) repeats: report the period
   (cells, steps), front state, and the window (front first). Prints one line per distinct
   (period, steps, state, window-rotation-class) with a count and an example start.
   Original orientation: deeper is left. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define TL 6000
int TW[4][2], TD[4][2], TQ[4][2], TH[4][2];
static int parse(const char *s) {
  int q = 0, k = 0;
  for (const char *p = s; *p; ) {
    if (*p == '_') { p++; continue; }
    for (int x = 0; x < 2; x++) {
      if (p[0] == '-' || p[2] == 'Z') TH[q][x] = 1;
      else { TH[q][x] = 0; TW[q][x] = p[0] - '0'; TD[q][x] = p[1] == 'R' ? 1 : -1; TQ[q][x] = p[2] - 'A'; }
      p += 3;
    }
    q++; k++;
  }
  return q;
}
typedef struct { int cells, steps, st; char win[256]; long count; char ex[512]; int exq; } G;
G gs[2000]; int ng = 0;
static unsigned char tape[TL];
int main(int argc, char **argv) {
  int nq = parse(argv[1]); int n0 = atoi(argv[2]), n1 = atoi(argv[3]);
  const char *lang = argv[4]; int W = atoi(argv[5]);
  long maxsteps = argc > 6 ? atol(argv[6]) : 20000000L;
  long samples = argc > 7 ? atol(argv[7]) : 0; unsigned long long rng = argc > 8 ? atoll(argv[8]) : 1;
  int bias = argc > 9 ? atoi(argv[9]) : 75;
  int ent[4] = {0};
  for (int q = 0; q < nq; q++) for (int x = 0; x < 2; x++) if (!TH[q][x] && TD[q][x] == -1) ent[TQ[q][x]] = 1;
  long nvis = 0, nglide = 0, nesc = 0, nlong = 0;
  for (int n = n0; n <= n1; n++) {
    long ncode = samples > 0 ? samples : (1L << (n - 1));
    for (long code = 0; code < ncode; code++) {
      static int w[TL]; w[n - 1] = 1;
      if (samples > 0) {
        for (int i = 0; i < n - 1; i++) { rng = rng * 6364136223846793005ULL + 1442695040888963407ULL; w[i] = ((rng >> 33) % 100) < (unsigned)bias;
          if (!strcmp(lang, "no00") && i > 0 && !w[i - 1]) w[i] = 1;
          if (!strcmp(lang, "no000") && i > 1 && !w[i - 1] && !w[i - 2]) w[i] = 1; }
      } else
      for (int i = 0; i < n - 1; i++) w[i] = (code >> i) & 1;
      int ok = 1;
      if (!strcmp(lang, "no00")) { for (int i = 0; i + 1 < n; i++) if (!w[i] && !w[i + 1]) ok = 0; }
      else if (!strcmp(lang, "no000")) { for (int i = 0; i + 2 < n; i++) if (!w[i] && !w[i + 1] && !w[i + 2]) ok = 0; }
      if (!ok) continue;
      for (int q0 = 0; q0 < nq; q0++) if (ent[q0]) {
        nvis++;
        int P0 = TL - 10;
        memset(tape, 0, sizeof tape);
        for (int i = 0; i < n; i++) tape[P0 - i] = w[i];
        int p = P0, q = q0, lo = P0 - n + 1;
        /* record table */
        static int rq[TL]; static long rs[TL]; static char rw[TL][256]; int nr = 0;
        int done = 0;
        for (long s = 0; s < maxsteps && !done; s++) {
          int x = tape[p];
          if (TH[q][x]) { done = 1; break; }
          tape[p] = TW[q][x]; p += TD[q][x]; q = TQ[q][x];
          if (p > P0) { done = 2; break; }
          if (p < 5) { nesc++; done = 3; break; }
          if (p < lo) {
            lo = p;
            if (P0 - p > n + 400) {
              char buf[256]; for (int i = 0; i < W; i++) buf[i] = '0' + tape[p + i]; buf[W] = 0;
              for (int r = nr - 1; r >= 0; r--) if (rq[r] == q && !strcmp(rw[r], buf)) {
                int cells = nr - r; long steps = s - rs[r];
                /* canonical window: the minimal over the period's records */
                int best = r; for (int r2 = r; r2 < nr; r2++) if (strcmp(rw[r2], rw[best]) < 0 || (strcmp(rw[r2], rw[best]) == 0 && rq[r2] < rq[best])) best = r2;
                int f = -1;
                for (int g = 0; g < ng; g++) if (gs[g].cells == cells && gs[g].steps == steps && gs[g].st == rq[best] && !strcmp(gs[g].win, rw[best])) { f = g; break; }
                if (f < 0 && ng < 2000) { f = ng++; gs[f].cells = cells; gs[f].steps = steps; gs[f].st = rq[best]; strcpy(gs[f].win, rw[best]); gs[f].count = 0; { int nn = n < 500 ? n : 500; for (int i = 0; i < nn; i++) gs[f].ex[i] = '0' + w[i]; gs[f].ex[nn] = 0; } gs[f].exq = q0; }
                if (f >= 0) gs[f].count++;
                nglide++; done = 4; break;
              }
              if (!done) { rq[nr] = q; rs[nr] = s; strcpy(rw[nr], buf); nr++; if (nr >= TL) { done = 5; } }
            }
          }
        }
        if (!done) nlong++;
      }
    }
  }
  printf("visits %ld gliders %ld escapes(no period) %ld fuel-out %ld\n", nvis, nglide, nesc, nlong);
  for (int g = 0; g < ng; g++) printf("%d cells / %d steps, state %c, window %s : %ld starts, e.g. %c on %s\n", gs[g].cells, gs[g].steps, 'A' + gs[g].st, gs[g].win, gs[g].count, 'A' + gs[g].exq, gs[g].ex);
  return 0;
}
