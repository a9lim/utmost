/* fcount.c: a frontier count for a (4, 2) machine, as Utmost/Descent.lean wants it.
 *
 *   fcount SPEC SIDE KL JL KR JR [out]
 *
 * SIDE is L or R: the marked classes are the frontier on that side, the head on a blank with a
 * blank half-tape beyond (left: a == 0 && s == 0; right: b == 0 && s == 0).
 *
 * Side automata: a half-tape is read from its far end; blanks there are skipped (state 0 is the
 * blank half-tape). From the first nonblank cell on, the state keeps the whole word read while it
 * is at most K + J cells long, and after that its first K cells (the far end) and its last J
 * cells (next to the head). KL, JL for the left side, KR, JR for the right.
 *
 * The class graph is the one Descent.check enumerates. g(c) = [c marked] + max g over
 * successors; finite iff no cycle of the class graph goes through a marked class. Prints the
 * number of classes, whether g is finite, its largest value, and (if out is given) the automata
 * and g.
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

/* An automaton: states numbered, table d[state][x]. Built by BFS over words. */
typedef struct { int k; int *d; } Aut;

/* state description: exact word (len <= K+J) or (far K, near J). Encode as key. */
typedef struct { int kind; int len; uint32_t far; uint32_t near; } St; /* kind 0 blank, 1 exact, 2 long */

static int K_, J_;
static St *sts; static int nst, cap_;
static int find(St s) {
  for (int i = 0; i < nst; i++)
    if (sts[i].kind == s.kind && sts[i].len == s.len && sts[i].far == s.far && sts[i].near == s.near) return i;
  if (nst == cap_) { cap_ = cap_ ? cap_ * 2 : 256; sts = realloc(sts, cap_ * sizeof(St)); }
  sts[nst] = s; return nst++;
}
static St next(St s, int x) {
  St t = s;
  if (s.kind == 0) {
    if (x == 0) return s;
    t.kind = 1; t.len = 1; t.far = 1; t.near = 0; return t;
  }
  if (s.kind == 1) {
    /* far holds the exact word, bit i = cell i from the far end */
    if (s.len < K_ + J_) { t.len = s.len + 1; t.far = s.far | ((uint32_t)x << s.len); return t; }
    /* becomes long: far = first K cells, near = last J cells (bit 0 = oldest of them) */
    uint32_t w = s.far | ((uint32_t)x << s.len);
    int L = s.len + 1;
    t.kind = 2; t.len = 0; t.far = w & ((1u << K_) - 1); t.near = (w >> (L - J_)) & ((1u << J_) - 1);
    return t;
  }
  t.near = ((s.near >> 1) | ((uint32_t)x << (J_ - 1))) & ((1u << J_) - 1);
  return t;
}
static Aut build(int K, int J) {
  K_ = K; J_ = J; sts = NULL; nst = 0; cap_ = 0;
  St z = {0, 0, 0, 0};
  find(z);
  int *d = NULL; int dc = 0;
  for (int i = 0; i < nst; i++) {
    for (int x = 0; x < 2; x++) {
      St t = next(sts[i], x);
      int j = find(t);
      if (2 * i + x >= dc) { dc = dc ? dc * 2 : 512; while (dc <= 2 * i + x) dc *= 2; d = realloc(d, dc * sizeof(int)); }
      d[2 * i + x] = j;
    }
  }
  Aut a = {nst, d};
  return a;
}

int main(int argc, char **argv) {
  parse(argv[1]);
  char side = argv[2][0];
  Aut AL = build(atoi(argv[3]), atoi(argv[4]));
  Aut AR = build(atoi(argv[5]), atoi(argv[6]));
  int kL = AL.k, kR = AR.k;
  long NC = (long)kL * 4 * 2 * kR;
#define CID(a, q, s, b) ((((long)(a) * 4 + (q)) * 2 + (s)) * kR + (b))
  fprintf(stderr, "side states %d x %d, %ld classes\n", kL, kR, NC);
  /* edges: count then fill (CSR) */
  long *deg = calloc(NC + 1, sizeof(long));
  for (int pass = 0; pass < 2; pass++) {
    long *pos = NULL; int *adj = NULL;
    (void)pos; (void)adj;
    break;
  }
  /* Build adjacency lists dynamically. Right moves: src (a,q,s,dR(b',x)) -> (dL(a,w),q',x,b').
     Left moves: src (dL(a',x),q,s,b) -> (a',q',x,dR(b,w)). */
  long ne = 0;
  for (int q = 0; q < 4; q++) for (int s = 0; s < 2; s++) {
    if (H[q][s]) continue;
    if (Dm[q][s]) { for (int a = 0; a < kL; a++) for (int bp = 0; bp < kR; bp++) for (int x = 0; x < 2; x++) { deg[CID(a, q, s, AR.d[2 * bp + x])]++; ne++; } }
    else { for (int ap = 0; ap < kL; ap++) for (int x = 0; x < 2; x++) for (int b = 0; b < kR; b++) { deg[CID(AL.d[2 * ap + x], q, s, b)]++; ne++; } }
  }
  long *off = calloc(NC + 1, sizeof(long));
  for (long c = 0; c < NC; c++) off[c + 1] = off[c] + deg[c];
  int *tgt = malloc(ne * sizeof(int));
  long *fill = calloc(NC, sizeof(long));
  for (int q = 0; q < 4; q++) for (int s = 0; s < 2; s++) {
    if (H[q][s]) continue;
    int w = W[q][s], q2 = Q[q][s];
    if (Dm[q][s]) { for (int a = 0; a < kL; a++) for (int bp = 0; bp < kR; bp++) for (int x = 0; x < 2; x++) {
      long src = CID(a, q, s, AR.d[2 * bp + x]);
      tgt[off[src] + fill[src]++] = (int)CID(AL.d[2 * a + w], q2, x, bp); } }
    else { for (int ap = 0; ap < kL; ap++) for (int x = 0; x < 2; x++) for (int b = 0; b < kR; b++) {
      long src = CID(AL.d[2 * ap + x], q, s, b);
      tgt[off[src] + fill[src]++] = (int)CID(ap, q2, x, AR.d[2 * b + w]); } }
  }
  fprintf(stderr, "%ld edges\n", ne);
  /* marked */
  char *mk = calloc(NC, 1);
  long nm = 0;
  for (int a = 0; a < kL; a++) for (int q = 0; q < 4; q++) for (int s = 0; s < 2; s++) for (int b = 0; b < kR; b++) {
    int m = side == 'L' ? (a == 0 && s == 0) : (b == 0 && s == 0);
    if (side == 'B') m = (a == 0 && s == 0) || (b == 0 && s == 0);
    mk[CID(a, q, s, b)] = m; nm += m;
  }
  /* Tarjan SCC iterative, then g by reverse topological order. */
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
        if (low[v] == idx[v]) {
          int w;
          do { w = stk[--sp]; on[w] = 0; comp[w] = ncomp; } while (w != v);
          ncomp++;
        }
      }
    }
  }
  /* components are numbered in reverse topological order (sinks first). A component is bad if it
     has a marked class and (more than one class, or a self loop). */
  long *csize = calloc(ncomp, sizeof(long));
  char *cmark = calloc(ncomp, 1), *cloop = calloc(ncomp, 1);
  for (long c = 0; c < NC; c++) { csize[comp[c]]++; if (mk[c]) cmark[comp[c]] = 1;
    for (long e = off[c]; e < off[c + 1]; e++) if (tgt[e] == c) cloop[comp[c]] = 1; }
  long bad = 0, badcls = 0;
  for (int k = 0; k < ncomp; k++) if (cmark[k] && (csize[k] > 1 || cloop[k])) { bad++; badcls += csize[k]; }
  printf("%s %c K/J %s/%s %s/%s: %d x %d side states, %ld classes, %ld marked, %d components, %ld bad (%ld classes)\n",
         argv[1], side, argv[3], argv[4], argv[5], argv[6], kL, kR, NC, nm, ncomp, bad, badcls);
  if (bad) {
    /* print a few marked classes on bad cycles, with sample words */
    int shown = 0;
    for (long c = 0; c < NC && shown < 8; c++) if (mk[c] && cmark[comp[c]] && (csize[comp[c]] > 1 || cloop[comp[c]])) {
      int b = c % kR, s = (c / kR) % 2, q = (c / kR / 2) % 4, a = c / kR / 8;
      printf("  bad marked class a=%d q=%c s=%d b=%d (component of %ld)\n", a, 'A' + q, s, b, csize[comp[c]]);
      shown++;
    }
    return 1;
  }
  /* g in order of components: sinks first (component index increasing = reverse topo). */
  int *g = calloc(NC, sizeof(int));
  /* process classes grouped by component index ascending */
  long *corder = malloc(NC * sizeof(long)), *cstart = calloc(ncomp + 1, sizeof(long));
  for (long c = 0; c < NC; c++) cstart[comp[c] + 1]++;
  for (int k = 0; k < ncomp; k++) cstart[k + 1] += cstart[k];
  long *cf = calloc(ncomp, sizeof(long));
  for (long c = 0; c < NC; c++) corder[cstart[comp[c]] + cf[comp[c]]++] = c;
  int gmax = 0;
  for (int k = 0; k < ncomp; k++) {
    /* within a component without marked classes, g is constant: max over edges leaving it */
    int best = 0;
    for (long i = cstart[k]; i < cstart[k + 1]; i++) {
      long c = corder[i];
      for (long e = off[c]; e < off[c + 1]; e++) if (comp[tgt[e]] != k && g[tgt[e]] > best) best = g[tgt[e]];
    }
    int val = best + (cmark[k] ? 1 : 0);
    for (long i = cstart[k]; i < cstart[k + 1]; i++) g[corder[i]] = val;
    if (val > gmax) gmax = val;
  }
  printf("  g finite, at most %d\n", gmax);
  if (argc > 7) {
    FILE *f = fopen(argv[7], "w");
    fprintf(f, "%d %d\n", kL, kR);
    for (int a = 0; a < kL; a++) fprintf(f, "%d %d%c", AL.d[2 * a], AL.d[2 * a + 1], a + 1 < kL ? ' ' : '\n');
    for (int b = 0; b < kR; b++) fprintf(f, "%d %d%c", AR.d[2 * b], AR.d[2 * b + 1], b + 1 < kR ? ' ' : '\n');
    for (long c = 0; c < NC; c++) fprintf(f, "%d%c", g[c], (c + 1) % kR ? ' ' : '\n');
    fclose(f);
  }
  return 0;
}
