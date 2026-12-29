/* survey.c: what the non-halting runs of one (4, 2) machine look like.

   survey SPEC L S [R SEED LMAX]

   Runs every start of span L (state, word of L cells, head on any cell) and R
   random starts (span 8..LMAX, head anywhere) for at most S steps each, and
   sorts the runs: H halts, C cycler (a configuration repeats), T translated
   cycler (two records on one side in one state with the cells read between them
   equal, as in evtc.py), else U, split by how each end of the support moved
   over the second half of the run: '-' not at all, 'l' by at most 3 cells
   (a counter's log growth), 's' by under a third of the support (a bouncer's
   square root), 'L' more (a glider's or sweeper's linear growth). For each
   kind it prints the count and up to EX examples (start, then the tape at S
   with runs of 4+ written as powers). Build: cc -O2 -o survey survey.c. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

static int M;
static int wr[8][2], mv[8][2], nx[8][2], hl[8][2];
static int EX = 3;
static char hstart[600];

static void parse(const char *s) {
  M = 0; int q = 0;
  const char *p = s;
  while (*p) {
    for (int x = 0; x < 2; x++) {
      if (p[0] == '-' || p[2] == 'Z') hl[q][x] = 1;
      else { hl[q][x] = 0; wr[q][x] = p[0] - '0'; mv[q][x] = p[1] == 'R' ? 1 : -1; nx[q][x] = p[2] - 'A'; }
      p += 3;
    }
    q++;
    if (*p == '_') p++;
  }
  M = q;
}

static uint8_t *tape; static long W;

static void rle(char *out, long lo, long hi, long head, int q) {
  /* greedy: a block of 1..6 cells repeated 3+ times (6+ cells, not crossing the head)
     is written (block)^k */
  char *o = out;
  o += sprintf(o, "%c:", 'A' + q);
  long i = lo;
  while (i <= hi) {
    if (i == head) { o += sprintf(o, "[%d]", tape[i]); i++; continue; }
    long lim = (head >= i && head <= hi) ? head : hi + 1;
    int bb = 0; long br = 0;
    for (int b = 1; b <= 6; b++) {
      long r = 1;
      while (i + (r + 1) * b <= lim && !memcmp(tape + i, tape + i + r * b, b)) r++;
      if (r >= 3 && r * b >= 4 && r * b > br * bb + (bb ? 1 : 0)) { bb = b; br = r; }
    }
    if (bb) {
      if (bb == 1) o += sprintf(o, " %d^%ld ", tape[i], br);
      else { *o++ = ' '; *o++ = '('; for (int k = 0; k < bb; k++) *o++ = '0' + tape[i + k]; o += sprintf(o, ")^%ld ", br); }
      i += br * bb;
    } else { *o++ = '0' + tape[i]; i++; }
    if (o - out > 400) { o += sprintf(o, "..."); break; }
  }
  *o = 0;
}

#define NK 64
static long kcount[NK]; static char kname[NK][8]; static int nk;
static char kex[NK][3][600]; static int kexn[NK];

static int kind(const char *nm) {
  for (int i = 0; i < nk; i++) if (!strcmp(kname[i], nm)) return i;
  strcpy(kname[nk], nm); kcount[nk] = 0; kexn[nk] = 0; return nk++;
}

static char regime(long d, long span) {
  if (d == 0) return '-';
  if (d <= 3) return 'l';
  if (3 * d < span) return 's';
  return 'L';
}

/* snapshot for cycler / tc detection */
static uint8_t *snapR, *snapL, *snapC;

static void runone(int q0, const uint8_t *w, int L, int h, long S, long *hmax) {
  long base = W / 2;
  long lo0 = base, hi0 = base + L - 1;
  memset(tape + base - S - 4, 0, 2 * S + L + 8);
  for (int i = 0; i < L; i++) tape[base + i] = w[i];
  long head = base + h; int q = q0;
  long lo = lo0 < head ? lo0 : head, hi = hi0 > head ? hi0 : head;
  /* cycler: Brent snapshot */
  long cT = 1, cHead = head; int cQ = q; long cLo = lo, cHi = hi;
  memcpy(snapC + cLo, tape + cLo, cHi - cLo + 1);
  /* right records */
  long rN = 0, rcN = 1; long rcPos = -1; int rcQ = -1; long rcMin = 0, rMinSince = head;
  long lN = 0, lcN = 1; long lcPos = -1; int lcQ = -1; long lcMax = 0, lMaxSince = head;
  long loH = 0, hiH = 0;
  char start[600]; rle(start, lo, hi, head, q);
  const char *res = 0; long t;
  for (t = 0; t < S; t++) {
    if (t == S / 2) { loH = lo; hiH = hi; }
    int s = tape[head];
    if (hl[q][s]) { res = "H"; if (t + 1 > *hmax) { *hmax = t + 1; strcpy(hstart, start); } break; }
    tape[head] = wr[q][s]; head += mv[q][s]; q = nx[q][s];
    if (head < rMinSince) rMinSince = head;
    if (head > lMaxSince) lMaxSince = head;
    if (head > hi) {
      hi = head; rN++;
      if (rcQ == q && rcPos >= 0) {
        long d = head - rcPos, m = rMinSince;
        if (m - d >= rcMin && !memcmp(snapR + (m - d), tape + m, head - m + 1)) { res = "T"; break; }
      }
      if (rN >= rcN) { rcN *= 2; rcPos = head; rcQ = q; rcMin = lo; memcpy(snapR + lo, tape + lo, hi - lo + 1); rMinSince = head; }
    }
    if (head < lo) {
      lo = head; lN++;
      if (lcQ == q && lcPos >= 0) {
        long d = lcPos - head, mx = lMaxSince;
        if (mx + d <= lcMax && !memcmp(snapL + head + d, tape + head, mx - head + 1)) { res = "T"; break; }
      }
      if (lN >= lcN) { lcN *= 2; lcPos = head; lcQ = q; lcMax = hi; memcpy(snapL + lo, tape + lo, hi - lo + 1); lMaxSince = head; }
    }
    if (q == cQ && head == cHead && lo == cLo && hi == cHi && !memcmp(snapC + lo, tape + lo, hi - lo + 1)) { res = "C"; break; }
    if (t + 1 == cT * 2) { cT *= 2; cHead = head; cQ = q; cLo = lo; cHi = hi; memcpy(snapC + lo, tape + lo, hi - lo + 1); }
  }
  char nm[8];
  if (res) strcpy(nm, res);
  else {
    long span = hi - lo + 1;
    nm[0] = 'U'; nm[1] = regime(loH - lo, span); nm[2] = regime(hi - hiH, span); nm[3] = 0;
  }
  int k = kind(nm); kcount[k]++;
  if (nm[0] != 'H' && kexn[k] < EX) {
    char fin[600]; rle(fin, lo, hi, head, q);
    snprintf(kex[k][kexn[k]++], 600, "%s  ->  %s", start, fin);
  }
}

int main(int argc, char **argv) {
  if (argc < 4) { fprintf(stderr, "survey SPEC L S [R SEED LMAX]\n"); return 1; }
  parse(argv[1]); int L = atoi(argv[2]); long S = atol(argv[3]);
  long R = argc > 4 ? atol(argv[4]) : 0; unsigned seed = argc > 5 ? atoi(argv[5]) : 1; int LMAX = argc > 6 ? atoi(argv[6]) : 64;
  if (getenv("EX")) EX = atoi(getenv("EX")); if (EX > 3) EX = 3;
  W = 2 * S + 2 * (LMAX > L ? LMAX : L) + 64;
  tape = calloc(W, 1); snapR = calloc(W, 1); snapL = calloc(W, 1); snapC = calloc(W, 1);
  uint8_t w[4096]; long hmax = 0;
  for (int q = 0; q < M; q++)
    for (long b = 0; b < (1L << L); b++) {
      for (int i = 0; i < L; i++) w[i] = (b >> i) & 1;
      for (int h = 0; h < L; h++) runone(q, w, L, h, S, &hmax);
    }
  srand(seed);
  for (long r = 0; r < R; r++) {
    int l = 8 + rand() % (LMAX - 7);
    for (int i = 0; i < l; i++) w[i] = rand() & 1;
    runone(rand() % M, w, l, rand() % l, S, &hmax);
  }
  printf("%s L=%d S=%ld R=%ld hmax=%ld from %s\n", argv[1], L, S, R, hmax, hstart);
  for (int k = 0; k < nk; k++) {
    printf("  %-4s %ld\n", kname[k], kcount[k]);
    for (int e = 0; e < kexn[k]; e++) printf("       %s\n", kex[k][e]);
  }
  return 0;
}
