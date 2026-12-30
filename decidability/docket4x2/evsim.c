// evsim: run a (4, 2) machine from many configurations and sort what it does.
//
//   cc -O2 -o evsim evsim.c
//   evsim [-r RUNS] [-s STEPS] [-x SPAN] [-X XSTEPS] < machines
//
// For each machine (standard text format, one a line) it runs RUNS random
// configurations at each of L = 8, 16, 32, 64, 128 cells (random state, head on
// a random cell, random cells, blank outside) for STEPS steps, and every
// configuration of SPAN cells (every state, head on every cell) for XSTEPS
// steps. A run ends in a halt, a translated cycler (two records beyond the
// input in the same state whose cells from the lowest cell visited between
// them to the record agree, shifted: sound), a cycler (a configuration seen
// again, Brent), or is left unresolved. Output, one line a machine:
//
//   machine halt tc cyc unres maxhalt worst growth
//
// `worst` is the configuration with the largest halting time, `growth` the
// exponent of record times (log t_n / log n over the last records) of the
// unresolved run with the most records, or "-".
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>

#define TAPE (1 << 22)
#define WIN 256
#define NREC 16

typedef struct { int halt; int w, d, q; } Tr;
static Tr tm[4][2];
static int nst = 4;

static int parse(const char *s) {
  int q = 0, x = 0;
  for (const char *p = s; *p && q < 4;) {
    if (*p == '_') { p++; continue; }
    if (p[0] == '-' || p[2] == 'Z') { tm[q][x].halt = 1; }
    else { tm[q][x].halt = 0; tm[q][x].w = p[0] - '0'; tm[q][x].d = p[1] == 'R' ? 1 : -1; tm[q][x].q = p[2] - 'A'; }
    p += 3; if (++x == 2) { x = 0; q++; }
  }
  return q == 4;
}

static uint8_t tape[TAPE];
static uint8_t snap[4][NREC][WIN];
static int64_t rt[4][NREC], rp[4][NREC];
static int rn[4];
static int64_t *hist;
static int64_t hcap;

enum { HALT, TC, CYC, UNRES };

static uint64_t rng = 88172645463325252ull;
static uint64_t rnd(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }

// records: number of right/left records beyond the input and their times
static int64_t recs, rec_t[64];
static int nrec_t;

static int run(int q, int64_t head, int64_t lo0, int64_t hi0, int64_t steps, int64_t *tout) {
  // tape cells outside [lo0, hi0] are blank; the caller cleared them
  int64_t lo = lo0, hi = hi0; // visited/support range
  if (head < lo) lo = head; if (head > hi) hi = head;
  int64_t maxp = hi, minp = lo; // record bounds
  for (int i = 0; i < 4; i++) rn[i] = 0;
  int ln[4] = {0, 0, 0, 0};
  static uint8_t lsnap[4][NREC][WIN];
  static int64_t lt[4][NREC], lp[4][NREC];
  // Brent
  int64_t bsave_t = 0; int bq = q; int64_t bh = head, blo = lo, bhi = hi;
  static uint8_t bsave[1 << 16]; int bvalid = 0;
  recs = 0; nrec_t = 0;
  for (int64_t t = 0; t < steps; t++) {
    if (t < hcap) hist[t] = head;
    int x = tape[head];
    Tr *r = &tm[q][x];
    if (r->halt) { *tout = t + 1; return HALT; }
    tape[head] = r->w; head += r->d; q = r->q;
    if (head < 1 || head >= TAPE - 1) { *tout = t; return UNRES; }
    if (head > maxp) {
      maxp = head; recs++;
      if (nrec_t < 64 && (recs & (recs - 1)) == 0) rec_t[nrec_t++] = t;
      // translated cycler check against stored right records in state q
      int64_t T = t + 1; // history index of this configuration is t+1
      if (T < hcap) {
        hist[T] = head;
        int n = rn[q];
        // scan back computing min since each stored record
        int64_t m = head; int k = n - 1; int64_t tt = T;
        while (k >= 0 && rt[q][k % NREC] >= 0) {
          int idx = k;
          int64_t t1 = rt[q][idx % NREC];
          if (T - t1 > 4 * WIN * 64) break;
          for (; tt >= t1; tt--) if (hist[tt] < m) m = hist[tt];
          int64_t p1 = rp[q][idx % NREC], dd = head - p1;
          if (p1 - m < WIN - 1 && dd > 0) {
            int ok = 1;
            for (int64_t c = m; c <= p1; c++)
              if (snap[q][idx % NREC][WIN - 1 - (p1 - c)] != tape[c + dd]) { ok = 0; break; }
            if (ok) { *tout = t; return TC; }
          }
          if (n - k >= NREC) break;
          k--;
        }
        int s = n % NREC; rt[q][s] = T; rp[q][s] = head;
        for (int i = 0; i < WIN; i++) { int64_t c = head - (WIN - 1) + i; snap[q][s][i] = c >= 0 ? tape[c] : 0; }
        rn[q] = n + 1;
      }
    }
    if (head < minp) {
      minp = head; recs++;
      if (nrec_t < 64 && (recs & (recs - 1)) == 0) rec_t[nrec_t++] = t;
      int64_t T = t + 1;
      if (T < hcap) {
        hist[T] = head;
        int n = ln[q];
        int64_t m = head; int k = n - 1; int64_t tt = T;
        while (k >= 0) {
          int idx = k;
          int64_t t1 = lt[q][idx % NREC];
          if (T - t1 > 4 * WIN * 64) break;
          for (; tt >= t1; tt--) if (hist[tt] > m) m = hist[tt];
          int64_t p1 = lp[q][idx % NREC], dd = p1 - head;
          if (m - p1 < WIN - 1 && dd > 0) {
            int ok = 1;
            for (int64_t c = p1; c <= m; c++)
              if (lsnap[q][idx % NREC][c - p1] != tape[c - dd]) { ok = 0; break; }
            if (ok) { *tout = t; return TC; }
          }
          if (n - k >= NREC) break;
          k--;
        }
        int s = n % NREC; lt[q][s] = T; lp[q][s] = head;
        for (int i = 0; i < WIN; i++) { int64_t c = head + i; lsnap[q][s][i] = c < TAPE ? tape[c] : 0; }
        ln[q] = n + 1;
      }
    }
    if (head < lo) lo = head; if (head > hi) hi = head;
    // Brent cycle check on the whole configuration
    if (bvalid && q == bq && head == bh && lo == blo && hi == bhi) {
      if (memcmp(bsave, tape + lo, hi - lo + 1) == 0) { *tout = t; return CYC; }
    }
    if (((t + 1) & t) == 0) {
      bq = q; bh = head; blo = lo; bhi = hi;
      if (hi - lo + 1 <= (int64_t)sizeof bsave) { memcpy(bsave, tape + lo, hi - lo + 1); bvalid = 1; }
      else bvalid = 0;
    }
    (void)bsave_t;
  }
  *tout = steps;
  // clear is done by caller via range
  return UNRES;
}

static int64_t g_lo, g_hi;

int main(int argc, char **argv) {
  int runs = 200; int64_t steps = 2000000; int span = 10; int64_t xsteps = 200000;
  for (int i = 1; i < argc; i++) {
    if (!strcmp(argv[i], "-r")) runs = atoi(argv[++i]);
    else if (!strcmp(argv[i], "-s")) steps = atoll(argv[++i]);
    else if (!strcmp(argv[i], "-x")) span = atoi(argv[++i]);
    else if (!strcmp(argv[i], "-X")) xsteps = atoll(argv[++i]);
  }
  hcap = (steps > xsteps ? steps : xsteps) + 2;
  hist = malloc(sizeof(int64_t) * hcap);
  char line[256];
  while (fgets(line, sizeof line, stdin)) {
    line[strcspn(line, "\r\n\t ")] = 0;
    if (!line[0] || line[0] == '#') continue;
    if (!parse(line)) { fprintf(stderr, "bad %s\n", line); continue; }
    int cnt[4] = {0, 0, 0, 0}; int64_t maxhalt = 0; char worst[300] = "-";
    double bestg = -1; int bestrecs = -1;
    int Ls[5] = {8, 16, 32, 64, 128};
    int64_t base = TAPE / 2;
    for (int li = 0; li < 5 + 1; li++) {
      int L, nconf; int exh = li == 5;
      if (!exh) { L = Ls[li]; nconf = runs; }
      else { L = span; nconf = nst * L * (1 << L); }
      for (int c = 0; c < nconf; c++) {
        int q; int64_t head; uint8_t cells[128];
        if (!exh) {
          q = rnd() % nst; head = base + rnd() % L;
          for (int i = 0; i < L; i++) cells[i] = rnd() & 1;
        } else {
          q = c % nst; int h = (c / nst) % L; int bits = c / (nst * L);
          head = base + h; for (int i = 0; i < L; i++) cells[i] = (bits >> i) & 1;
        }
        for (int i = 0; i < L; i++) tape[base + i] = cells[i];
        int64_t tout;
        int o = run(q, head, base, base + L - 1, exh ? xsteps : steps, &tout);
        // clear the tape: everything the run could touch
        int64_t reach = (exh ? xsteps : steps) + L + 2;
        int64_t a = base - reach, b = base + reach; if (a < 0) a = 0; if (b > TAPE) b = TAPE;
        // cheaper: clear a window around the base by run length actually used
        a = base - tout - 2; b = base + L + tout + 2; if (a < 0) a = 0; if (b > TAPE) b = TAPE;
        memset(tape + a, 0, b - a);
        cnt[o]++;
        if (o == HALT && tout > maxhalt) {
          maxhalt = tout;
          char *w = worst; w += sprintf(w, "%c:", 'A' + q);
          for (int i = 0; i < L; i++) w += sprintf(w, (base + i == head) ? "[%d]" : "%d", cells[i]);
        }
        if (o == UNRES && nrec_t >= 4) {
          double g = log((double)rec_t[nrec_t - 1] + 1) / log((double)(1ll << (nrec_t - 1)));
          if (nrec_t > bestrecs) { bestrecs = nrec_t; bestg = g; }
        }
      }
    }
    (void)g_lo; (void)g_hi;
    if (bestg < 0) printf("%s\t%d\t%d\t%d\t%d\t%lld\t%s\t-\n", line, cnt[0], cnt[1], cnt[2], cnt[3], (long long)maxhalt, worst);
    else printf("%s\t%d\t%d\t%d\t%d\t%lld\t%s\t%.2f\n", line, cnt[0], cnt[1], cnt[2], cnt[3], (long long)maxhalt, worst, bestg);
    fflush(stdout);
  }
  return 0;
}
