/* bsurvey.c: a survey of (4, 2) machines from arbitrary configurations, by
 * shape (4x2-bouncers.md section 1).
 *
 *   cc -O2 -o bsurvey bsurvey.c
 *   bsurvey SPEC [STEPS] [PER_L] [SEED]
 *
 * For one machine: every start of 8 cells (each state, each head cell) and
 * PER_L random starts at each of L = 8, 16, 32, 64, 128 cells (random state,
 * head on a random cell), STEPS steps each (default 1,000,000). A run ends as
 *   H  halted
 *   T  a translated cycler, by a sound check: two records beyond the input on
 *      the same side in the same state whose cells, from the farthest cell
 *      visited between them back from the record to the record, agree
 *      shifted (cells beyond a record beyond the input are blank)
 *   B  records growing quadratically (time of the n-th record ~ n^e, e < 2.6)
 *   C  records growing faster (e >= 2.6: counter-like)
 *   L  records growing linearly but no cycler found
 *   U  too few records to say
 * One output line: SPEC, counts of each, the largest halting time, and the
 * first start of each non-halting kind.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

#define W (1 << 22)
static unsigned char tape[2 * W];
static int wr[4][2], mv[4][2], nx[4][2], hl[4][2];

static int parse(const char *s) {
  int q = 0, k = 0;
  for (const char *p = s; *p; ) {
    if (*p == '_') { q++; k = 0; p++; continue; }
    if (p[0] == '-') { hl[q][k] = 1; }
    else { hl[q][k] = 0; wr[q][k] = p[0] - '0'; mv[q][k] = p[1] == 'L' ? -1 : 1; nx[q][k] = p[2] - 'A'; }
    k++; p += 3;
  }
  return q == 3;
}

static unsigned long long rng = 88172645463325252ULL;
static unsigned long long xr(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }

#define MAXREC 200000
typedef struct { long t; int pos, q; } rec;
static rec rr[MAXREC], lr[MAXREC];
static int gmin, gmax; /* extent of the head over the run, for clearing */

/* snapshot storage for the cycler check: tape window at a record */
#define SNAPN 64
typedef struct { long t; int pos, q, m; int len; unsigned char *cells; } snap;

static char kind; static long htime;

static void runone(int q, int lo, int hi, int head, long steps) {
  /* tape cells [lo, hi] hold the input; everything else blank */
  int pos = head, maxp = hi, minp = lo;
  int nr = 0, nl = 0;
  if (pos > maxp) maxp = pos; if (pos < minp) minp = pos;
  int inR = hi, inL = lo; /* input extent */
  long t;
  /* snapshots of the last few records each side, for the cycler check */
  static snap sR[SNAPN], sL[SNAPN];
  static int init = 0;
  if (!init) { for (int i = 0; i < SNAPN; i++) { sR[i].cells = malloc(1 << 16); sL[i].cells = malloc(1 << 16); } init = 1; }
  int nsR = 0, nsL = 0;
  kind = 'U'; htime = -1;
  int curMinR = pos, curMaxL = pos;
  gmin = lo < pos ? lo : pos; gmax = hi > pos ? hi : pos;
  for (t = 0; t < steps; t++) {
    if (pos < curMinR) curMinR = pos;
    if (pos > curMaxL) curMaxL = pos;
    if (pos < gmin) gmin = pos;
    if (pos > gmax) gmax = pos;
    int s = tape[W + pos];
    if (hl[q][s]) { kind = 'H'; htime = t + 1; return; }
    tape[W + pos] = wr[q][s]; pos += mv[q][s]; q = nx[q][s];
    if (pos > maxp) {
      maxp = pos;
      if (pos > inR) {
        if (nr < MAXREC) { rr[nr].t = t + 1; rr[nr].pos = pos; rr[nr].q = q; nr++; }
        /* cycler check against stored snapshots in the same state */
        for (int i = 0; i < nsR && i < SNAPN; i++) if (curMinR < sR[i].m) sR[i].m = curMinR;
        curMinR = pos;
        for (int i = 0; i < nsR && i < SNAPN; i++) {
          snap *sp = &sR[i];
          if (sp->q != q) continue;
          int m = sp->m;
          int d = sp->pos - m; /* how far back from the earlier record the run reached */
          if (d < 0) d = 0;
          if (d >= sp->len) continue;
          int sh = pos - sp->pos, ok = 1;
          for (int j = 0; j <= d && ok; j++) if (sp->cells[j] != tape[W + pos - j]) ok = 0;
          (void)sh;
          if (ok) { kind = 'T'; htime = t + 1; return; }
        }
        /* store a snapshot every 2^k-th record and the recent ones */
        if ((nr & (nr - 1)) == 0 || nr % 7 == 0) {
          snap *sp = &sR[nsR % SNAPN]; nsR++;
          sp->t = t + 1; sp->pos = pos; sp->q = q; sp->m = pos;
          int len = pos - (inL < minp ? inL : minp) + 1; if (len > (1 << 16)) len = 1 << 16;
          sp->len = len;
          for (int j = 0; j < len; j++) sp->cells[j] = tape[W + pos - j];
        }
      }
    }
    if (pos < minp) {
      minp = pos;
      if (pos < inL) {
        if (nl < MAXREC) { lr[nl].t = t + 1; lr[nl].pos = pos; lr[nl].q = q; nl++; }
        for (int i = 0; i < nsL && i < SNAPN; i++) if (curMaxL > sL[i].m) sL[i].m = curMaxL;
        curMaxL = pos;
        for (int i = 0; i < nsL && i < SNAPN; i++) {
          snap *sp = &sL[i];
          if (sp->q != q) continue;
          int m = sp->m;
          int d = m - sp->pos;
          if (d < 0) d = 0;
          if (d >= sp->len) continue;
          int ok = 1;
          for (int j = 0; j <= d && ok; j++) if (sp->cells[j] != tape[W + pos + j]) ok = 0;
          if (ok) { kind = 'T'; htime = t + 1; return; }
        }
        if ((nl & (nl - 1)) == 0 || nl % 7 == 0) {
          snap *sp = &sL[nsL % SNAPN]; nsL++;
          sp->t = t + 1; sp->pos = pos; sp->q = q; sp->m = pos;
          int len = (inR > maxp ? inR : maxp) - pos + 1; if (len > (1 << 16)) len = 1 << 16;
          sp->len = len;
          for (int j = 0; j < len; j++) sp->cells[j] = tape[W + pos + j];
        }
      }
    }
    if (pos <= -W + 2 || pos >= W - 2) break;
  }
  /* classify by record growth */
  int n = nr + nl;
  if (n < 24) { kind = 'U'; return; }
  /* merge record times */
  long *ts = malloc(sizeof(long) * n); int a = 0, b = 0, k = 0;
  while (a < nr || b < nl) { if (b >= nl || (a < nr && rr[a].t < lr[b].t)) ts[k++] = rr[a++].t; else ts[k++] = lr[b++].t; }
  double e = log((double)ts[n - 1] / (double)ts[n / 4 - 1]) / log((double)n / (double)(n / 4));
  free(ts);
  kind = e < 1.4 ? 'L' : e < 2.6 ? 'B' : 'C';
}

static void clearrange(int lo, int hi) { memset(tape + W + lo, 0, hi - lo + 1); }

int main(int argc, char **argv) {
  if (argc < 2 || !parse(argv[1])) { fprintf(stderr, "usage: bsurvey SPEC [STEPS] [PER_L] [SEED]\n"); return 1; }
  long steps = argc > 2 ? atol(argv[2]) : 1000000;
  int perL = argc > 3 ? atoi(argv[3]) : 100;
  if (argc > 4) rng = strtoull(argv[4], 0, 10) * 2654435761ULL + 1;
  long cnt[128] = {0}; long hmaxt = 0; char ex[128][128]; memset(ex, 0, sizeof ex); char hex_[512] = "";
  int Ls[5] = {8, 16, 32, 64, 128};
  char buf[512];
  /* exhaustive 8-cell starts, then random ones */
  long total = 4L * 8 * 256 + 5L * perL;
  for (long r = 0; r < total; r++) {
    int L, q, head; unsigned char cells[128];
    if (r < 4L * 8 * 256) { L = 8; q = r / (8 * 256); head = (r / 256) % 8; int bits = r % 256; for (int j = 0; j < 8; j++) cells[j] = (bits >> j) & 1; }
    else { long i = r - 4L * 8 * 256; L = Ls[i / perL]; q = xr() % 4; head = xr() % L; for (int j = 0; j < L; j++) cells[j] = xr() & 1; }
    long st = r < 4L * 8 * 256 ? steps / 10 : steps;
    for (int j = 0; j < L; j++) tape[W + j - head] = cells[j];
    runone(q, -head, L - 1 - head, 0, st);
    /* clear the used tape */
    clearrange(gmin - 2, gmax + 2);
    cnt[(int)kind]++;
    if (kind == 'H' && htime > hmaxt) {
      hmaxt = htime;
      int p = 0; p += sprintf(hex_ + p, "%c:", 'A' + q);
      for (int j = 0; j < L; j++) p += sprintf(hex_ + p, j == head ? "[%d]" : "%d", cells[j]);
    }
    if (kind != 'H' && !ex[(int)kind][0]) {
      int p = 0; p += sprintf(buf + p, "%c:", 'A' + q);
      for (int j = 0; j < L; j++) p += sprintf(buf + p, j == head ? "[%d]" : "%d", cells[j]);
      strncpy(ex[(int)kind], buf, 127);
    }
  }
  printf("%s\tH=%ld\tT=%ld\tB=%ld\tC=%ld\tL=%ld\tU=%ld\thmax=%ld", argv[1], cnt['H'], cnt['T'], cnt['B'], cnt['C'], cnt['L'], cnt['U'], hmaxt);
  const char *ks = "TBCLU";
  for (int i = 0; ks[i]; i++) if (ex[(int)ks[i]][0]) printf("\t%c:%s", ks[i], ex[(int)ks[i]]);
  printf("\thmax_start=%s\n", hex_);
  return 0;
}
