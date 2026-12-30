/* fprod.c: a frontier count over (closed-set automata) x (windows), as Utmost/Descent.lean wants.
 *
 *   fprod SPEC AFILE KL JL KR JR [out]
 *
 * AFILE (lean2a.py): the closed set A of an `utmost rank --exempt` certificate and its exempt set E.
 * Side automata of B: pairs (A state, window state), reachable from (0, 0); a window keeps the
 * whole word while it is at most K + J cells long (blanks at the far end skipped), then its first K
 * cells (far end) and last J (next to the head). Marked classes of B: E and not N, read through the
 * A component. The class graph is the one Descent.check enumerates; g(c) = [c marked] + max g over
 * successors, finite iff no cycle goes through a marked class.
 * out: kLB kRB / dLB / dRB / projL / projR / g (one line each).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

static int W[4][2], Dm[4][2], Q[4][2], H[4][2];
static void parse(const char *s) {
  int q = 0, k = 0;
  for (const char *p = s; *p;) {
    if (*p == '_') { q++; k = 0; p++; continue; }
    if (p[0] == '-') H[q][k] = 1;
    else { H[q][k] = 0; W[q][k] = p[0] - '0'; Dm[q][k] = p[1] == 'L' ? 0 : 1; Q[q][k] = p[2] - 'A'; }
    k++; p += 3;
  }
}
typedef struct { int kind, len; uint32_t far, near; } St;
static int K_, J_;
static St *sts; static int nst, cap_;
static int findst(St s) {
  for (int i = 0; i < nst; i++)
    if (sts[i].kind == s.kind && sts[i].len == s.len && sts[i].far == s.far && sts[i].near == s.near) return i;
  if (nst == cap_) { cap_ = cap_ ? cap_ * 2 : 256; sts = realloc(sts, cap_ * sizeof(St)); }
  sts[nst] = s; return nst++;
}
static St nextst(St s, int x) {
  St t = s;
  if (s.kind == 0) { if (x == 0) return s; t.kind = 1; t.len = 1; t.far = 1; t.near = 0; return t; }
  if (s.kind == 1) {
    if (s.len < K_ + J_) { t.len = s.len + 1; t.far = s.far | ((uint32_t)x << s.len); return t; }
    uint32_t w = s.far | ((uint32_t)x << s.len); int L = s.len + 1;
    t.kind = 2; t.len = 0; t.far = K_ ? (w & ((1u << K_) - 1)) : 0;
    t.near = J_ ? ((w >> (L - J_)) & ((1u << J_) - 1)) : 0; return t;
  }
  if (J_) t.near = ((s.near >> 1) | ((uint32_t)x << (J_ - 1))) & ((1u << J_) - 1);
  return t;
}
typedef struct { int k; int *d; St *st; int K, J; } Aut;
static Aut window(int K, int J) {
  K_ = K; J_ = J; sts = NULL; nst = 0; cap_ = 0;
  St z = {0, 0, 0, 0}; findst(z);
  int *d = NULL; int dc = 0;
  for (int i = 0; i < nst; i++) for (int x = 0; x < 2; x++) {
    St t = nextst(sts[i], x); int j = findst(t);
    if (2 * i + x >= dc) { dc = dc ? dc * 2 : 512; while (dc <= 2 * i + x) dc *= 2; d = realloc(d, dc * sizeof(int)); }
    d[2 * i + x] = j;
  }
  Aut a = {nst, d, sts, K, J}; return a;
}
/* factor counts: started flag, last symbol, count of each length-2 factor capped at FC */
static Aut factors(int c) {
  if (c <= 0) { int *d = malloc(2 * sizeof(int)); d[0] = d[1] = 0; Aut a = {1, d, NULL, 0, 0}; return a; }
  int base = c + 1, nc = base * base * base * base; /* state 0 blank; 1 + (last*nc + code) */
  int k = 1 + 2 * nc; int *d = malloc(2 * k * sizeof(int));
  d[0] = 0; d[1] = 1 + 1 * nc + 0;
  for (int st = 1; st < k; st++) { int last = (st - 1) / nc, code = (st - 1) % nc;
    for (int x = 0; x < 2; x++) { int f = last * 2 + x, cnt[4], cc = code;
      for (int i = 0; i < 4; i++) { cnt[i] = cc % base; cc /= base; }
      if (cnt[f] < c) cnt[f]++;
      int nc2 = 0; for (int i = 3; i >= 0; i--) nc2 = nc2 * base + cnt[i];
      d[2 * st + x] = 1 + x * nc + nc2; } }
  Aut a = {k, d, NULL, 0, 0}; return a;
}
/* product of two automata, reachable from (0,0) */
static Aut prod2(Aut u, Aut v) {
  int cap = 1024, n = 1; int *pu = malloc(cap * sizeof(int)), *pv = malloc(cap * sizeof(int));
  int *map = malloc((long)u.k * v.k * sizeof(int)); for (long i = 0; i < (long)u.k * v.k; i++) map[i] = -1;
  int *d = malloc(2 * cap * sizeof(int)); map[0] = 0; pu[0] = pv[0] = 0;
  for (int i = 0; i < n; i++) for (int x = 0; x < 2; x++) {
    int a2 = u.d[2 * pu[i] + x], b2 = v.d[2 * pv[i] + x]; long key = (long)a2 * v.k + b2;
    if (map[key] < 0) { if (n == cap) { cap *= 2; pu = realloc(pu, cap * sizeof(int)); pv = realloc(pv, cap * sizeof(int)); d = realloc(d, 2 * cap * sizeof(int)); }
      map[key] = n; pu[n] = a2; pv[n] = b2; n++; }
    d[2 * i + x] = map[key]; }
  Aut r = {n, d, NULL, 0, 0}; free(pv); free(map); return r;
}
/* product of A's side automaton (kA states, table dA) with a window, reachable from (0,0) */
static int *PW_L, *PW_R, *PW_cur;
static Aut product(int kA, int *dA, Aut w, int **proj) {
  int cap = 1024, n = 0; int *pa = malloc(cap * sizeof(int)), *pw = malloc(cap * sizeof(int));
  int *map = malloc((long)kA * w.k * sizeof(int)); for (long i = 0; i < (long)kA * w.k; i++) map[i] = -1;
  int *d = malloc(2 * cap * sizeof(int));
  map[0] = 0; pa[0] = 0; pw[0] = 0; n = 1;
  for (int i = 0; i < n; i++) for (int x = 0; x < 2; x++) {
    int a2 = dA[2 * pa[i] + x], w2 = w.d[2 * pw[i] + x];
    long key = (long)a2 * w.k + w2;
    if (map[key] < 0) {
      if (n == cap) { cap *= 2; pa = realloc(pa, cap * sizeof(int)); pw = realloc(pw, cap * sizeof(int)); d = realloc(d, 2 * cap * sizeof(int)); }
      map[key] = n; pa[n] = a2; pw[n] = w2; n++;
    }
    d[2 * i + x] = map[key];
  }
  PW_cur = pw; *proj = pa; Aut r = {n, d, NULL, 0, 0}; return r;
}
int main(int argc, char **argv) {
  parse(argv[1]);
  FILE *f = fopen(argv[2], "r"); int m, n, kAL, kAR;
  if (fscanf(f, "%d %d %d %d", &m, &n, &kAL, &kAR) != 4 || m != 4 || n != 2) { fprintf(stderr, "bad AFILE\n"); return 2; }
  int *dAL = malloc(kAL * 2 * sizeof(int)), *dAR = malloc(kAR * 2 * sizeof(int));
  for (int i = 0; i < kAL * 2; i++) if (fscanf(f, "%d", &dAL[i]) != 1) return 2;
  for (int i = 0; i < kAR * 2; i++) if (fscanf(f, "%d", &dAR[i]) != 1) return 2;
  long tot = (long)kAL * 8 * kAR; char *Nb = malloc(tot + 2), *Eb = malloc(tot + 2);
  if (fscanf(f, "%s", Nb) != 1 || fscanf(f, "%s", Eb) != 1) return 2;
  fclose(f);
  Aut WL = window(atoi(argv[3]), atoi(argv[4])), WR = window(atoi(argv[5]), atoi(argv[6]));
  int FC = getenv("FC") ? atoi(getenv("FC")) : 0;
  Aut FL = factors(FC), FR = factors(FC);
  Aut WL0 = WL, WR0 = WR;
  if (FC > 0) { WL = prod2(WL0, FL); WR = prod2(WR0, FR); WL.st = NULL; WR.st = NULL; }
  int *pL, *pR;
  Aut BL = product(kAL, dAL, WL, &pL); PW_L = PW_cur; Aut BR = product(kAR, dAR, WR, &pR); PW_R = PW_cur;
  int kL = BL.k, kR = BR.k;
  long NC = (long)kL * 8 * kR;
#define CID(a, q, s, b) ((((long)(a) * 4 + (q)) * 2 + (s)) * kR + (b))
#define AID(a, q, s, b) ((((long)(a) * 4 + (q)) * 2 + (s)) * kAR + (b))
  long *deg = calloc(NC + 1, sizeof(long)); long ne = 0;
  for (int q = 0; q < 4; q++) for (int s = 0; s < 2; s++) {
    if (H[q][s]) continue;
    if (Dm[q][s]) { for (int a = 0; a < kL; a++) for (int bp = 0; bp < kR; bp++) for (int x = 0; x < 2; x++) { deg[CID(a, q, s, BR.d[2 * bp + x])]++; ne++; } }
    else { for (int ap = 0; ap < kL; ap++) for (int x = 0; x < 2; x++) for (int b = 0; b < kR; b++) { deg[CID(BL.d[2 * ap + x], q, s, b)]++; ne++; } }
  }
  long *off = calloc(NC + 1, sizeof(long));
  for (long c = 0; c < NC; c++) off[c + 1] = off[c] + deg[c];
  int *tgt = malloc(ne * sizeof(int)); long *fill = calloc(NC, sizeof(long));
  for (int q = 0; q < 4; q++) for (int s = 0; s < 2; s++) {
    if (H[q][s]) continue;
    int w = W[q][s], q2 = Q[q][s];
    if (Dm[q][s]) { for (int a = 0; a < kL; a++) for (int bp = 0; bp < kR; bp++) for (int x = 0; x < 2; x++) {
      long src = CID(a, q, s, BR.d[2 * bp + x]); tgt[off[src] + fill[src]++] = (int)CID(BL.d[2 * a + w], q2, x, bp); } }
    else { for (int ap = 0; ap < kL; ap++) for (int x = 0; x < 2; x++) for (int b = 0; b < kR; b++) {
      long src = CID(BL.d[2 * ap + x], q, s, b); tgt[off[src] + fill[src]++] = (int)CID(ap, q2, x, BR.d[2 * b + w]); } }
  }
  char *mk = calloc(NC, 1); long nm = 0;
  for (int a = 0; a < kL; a++) for (int q = 0; q < 4; q++) for (int s = 0; s < 2; s++) for (int b = 0; b < kR; b++) {
    long ai = AID(pL[a], q, s, pR[b]);
    int v = Eb[ai] == '1' && Nb[ai] != '1';
    mk[CID(a, q, s, b)] = v; nm += v;
  }
  int *idx = malloc(NC * sizeof(int)), *low = malloc(NC * sizeof(int)), *comp = malloc(NC * sizeof(int));
  char *on = calloc(NC, 1);
  for (long c = 0; c < NC; c++) idx[c] = -1;
  int *stk = malloc(NC * sizeof(int)); long sp = 0;
  int *cs = malloc(NC * sizeof(int)); long *ce = malloc(NC * sizeof(long)); long csp = 0;
  int counter = 0, ncomp = 0;
  for (long r = 0; r < NC; r++) {
    if (idx[r] >= 0) continue;
    cs[csp] = (int)r; ce[csp] = off[r]; csp++;
    idx[r] = low[r] = counter++; stk[sp++] = (int)r; on[r] = 1;
    while (csp) {
      int v = cs[csp - 1];
      if (ce[csp - 1] < off[v + 1]) {
        int w = tgt[ce[csp - 1]++];
        if (idx[w] < 0) { idx[w] = low[w] = counter++; stk[sp++] = w; on[w] = 1; cs[csp] = w; ce[csp] = off[w]; csp++; }
        else if (on[w] && idx[w] < low[v]) low[v] = idx[w];
      } else {
        csp--;
        if (csp) { int u = cs[csp - 1]; if (low[v] < low[u]) low[u] = low[v]; }
        if (low[v] == idx[v]) { int w; do { w = stk[--sp]; on[w] = 0; comp[w] = ncomp; } while (w != v); ncomp++; }
      }
    }
  }
  long *csize = calloc(ncomp, sizeof(long)); char *cmark = calloc(ncomp, 1), *cloop = calloc(ncomp, 1);
  for (long c = 0; c < NC; c++) { csize[comp[c]]++; if (mk[c]) cmark[comp[c]] = 1;
    for (long e = off[c]; e < off[c + 1]; e++) if (tgt[e] == c) cloop[comp[c]] = 1; }
  long bad = 0, badcls = 0;
  for (int k = 0; k < ncomp; k++) if (cmark[k] && (csize[k] > 1 || cloop[k])) { bad++; badcls += csize[k]; }
  printf("%s K/J %s/%s %s/%s: %d x %d side states (windows %d, %d), %ld classes, %ld marked, %ld bad components (%ld classes)",
         argv[1], argv[3], argv[4], argv[5], argv[6], kL, kR, WL.k, WR.k, NC, nm, bad, badcls);
  if (bad) {
    printf("\n"); int shown = 0;
    for (long c = 0; c < NC && shown < 6; c++) if (mk[c] && cmark[comp[c]] && (csize[comp[c]] > 1 || cloop[comp[c]])) {
      int b = c % kR, s = (c / kR) % 2, q = (c / kR / 2) % 4, a = c / kR / 8;
      printf("  bad marked class a=%d(A%d) q=%c s=%d b=%d(A%d) (component of %ld)\n", a, pL[a], 'A' + q, s, b, pR[b], csize[comp[c]]);
      shown++;
    }
    if (getenv("CYCLE")) {
      long c0 = -1;
      for (long c = 0; c < NC; c++) if (mk[c] && cmark[comp[c]] && (csize[comp[c]] > 1 || cloop[comp[c]])) { c0 = c; break; }
      long *par = malloc(NC * sizeof(long)); for (long c = 0; c < NC; c++) par[c] = -2;
      long *qu = malloc(NC * sizeof(long)); long qh = 0, qt = 0; long hit = -1;
      for (long e = off[c0]; e < off[c0 + 1]; e++) { long w = tgt[e]; if (comp[w] == comp[c0] && par[w] == -2) { par[w] = c0; qu[qt++] = w; if (w == c0) hit = w; } }
      while (qh < qt && hit < 0) { long v = qu[qh++];
        for (long e = off[v]; e < off[v + 1]; e++) { long w = tgt[e]; if (comp[w] != comp[c0]) continue;
          if (w == c0) { hit = v; break; }
          if (par[w] == -2) { par[w] = v; qu[qt++] = w; } } }
      long path[100000]; int np = 0; long v = hit; path[np++] = c0;
      while (v != c0 && np < 99999) { path[np++] = v; v = par[v]; }
      printf("  cycle of %d classes (reversed order: last printed first visited):\n", np);
      for (int i = np - 1; i >= 0; i--) { long c = path[i]; int b = c % kR, s = (c / kR) % 2, q = (c / kR / 2) % 4, a = c / kR / 8;
        if (!WL.st) { printf("   %s A%d q=%c s=%d A%d\n", mk[c] ? "*" : " ", pL[a], 'A' + q, s, pR[b]); continue; }
        St wl = WL.st[PW_L[a]], wr = WR.st[PW_R[b]];
        char sl[64], sr[64]; int k;
        /* left half read far->near: far bits then near */
        if (wl.kind == 0) strcpy(sl, "_"); else if (wl.kind == 1) { for (k = 0; k < wl.len; k++) sl[k] = '0' + ((wl.far >> k) & 1); sl[k] = 0; }
        else { int p = 0; for (k = 0; k < WL.K; k++) sl[p++] = '0' + ((wl.far >> k) & 1); sl[p++] = '~'; for (k = 0; k < WL.J; k++) sl[p++] = '0' + ((wl.near >> k) & 1); sl[p] = 0; }
        /* right half read far->near too; print it near->far (tape order) */
        char tmp[64];
        if (wr.kind == 0) strcpy(sr, "_"); else if (wr.kind == 1) { for (k = 0; k < wr.len; k++) tmp[k] = '0' + ((wr.far >> k) & 1); tmp[k] = 0; int L = k; for (k = 0; k < L; k++) sr[k] = tmp[L - 1 - k]; sr[L] = 0; }
        else { int p = 0; for (k = WR.J - 1; k >= 0; k--) sr[p++] = '0' + ((wr.near >> k) & 1); sr[p++] = '~'; for (k = WR.K - 1; k >= 0; k--) sr[p++] = '0' + ((wr.far >> k) & 1); sr[p] = 0; }
        printf("   %s A%d|%s %c[%d] %s|A%d%s\n", mk[c] ? "*" : " ", pL[a], sl, 'A' + q, s, sr, pR[b], "");
      }
    }
    return 1;
  }
  int *g = calloc(NC, sizeof(int));
  long *corder = malloc(NC * sizeof(long)), *cstart = calloc(ncomp + 1, sizeof(long));
  for (long c = 0; c < NC; c++) cstart[comp[c] + 1]++;
  for (int k = 0; k < ncomp; k++) cstart[k + 1] += cstart[k];
  long *cf = calloc(ncomp, sizeof(long));
  for (long c = 0; c < NC; c++) corder[cstart[comp[c]] + cf[comp[c]]++] = c;
  int gmax = 0;
  for (int k = 0; k < ncomp; k++) {
    int best = 0;
    for (long i = cstart[k]; i < cstart[k + 1]; i++) { long c = corder[i];
      for (long e = off[c]; e < off[c + 1]; e++) if (comp[tgt[e]] != k && g[tgt[e]] > best) best = g[tgt[e]]; }
    int val = best + (cmark[k] ? 1 : 0);
    for (long i = cstart[k]; i < cstart[k + 1]; i++) g[corder[i]] = val;
    if (val > gmax) gmax = val;
  }
  printf(", g finite, at most %d\n", gmax);
  if (argc > 7) {
    FILE *o = fopen(argv[7], "w");
    fprintf(o, "%d %d\n", kL, kR);
    for (int i = 0; i < 2 * kL; i++) fprintf(o, "%d%c", BL.d[i], i + 1 < 2 * kL ? ' ' : '\n');
    for (int i = 0; i < 2 * kR; i++) fprintf(o, "%d%c", BR.d[i], i + 1 < 2 * kR ? ' ' : '\n');
    for (int i = 0; i < kL; i++) fprintf(o, "%d%c", pL[i], i + 1 < kL ? ' ' : '\n');
    for (int i = 0; i < kR; i++) fprintf(o, "%d%c", pR[i], i + 1 < kR ? ' ' : '\n');
    for (long c = 0; c < NC; c++) fprintf(o, "%d%c", g[c], c + 1 < NC ? ' ' : '\n');
    fclose(o);
  }
  return 0;
}
