/* desc2.c: count over given side automata that falls at marked classes (Utmost/Descent.lean's check).
 *   desc2 MACHINE L.txt R.txt SPEC [out-prefix]
 * L.txt/R.txt: one line per state "next0 next1"; state 0 initial and dA(a,x)=0 iff a=0,x=0 (checked).
 * SPEC as desc.c: Q S lf rf lctx/rctx, comma separated; lf/rf in b (blank = state 0), n, *;
 * ctx = nearest cells; a state matches if some word reaching it ends (nearest) with ctx.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static int KL, KR, M = 4;
static int *TLt, *TRt; /* tables */
static int TW[4][2], TD[4][2], TQ[4][2];
static int *invLs, *invLn, *invRs, *invRn; /* preimage lists: for state a, symbol x: list */
static void readt(const char *fn, int **t, int *k) {
    FILE *f = fopen(fn, "r"); if (!f) { perror(fn); exit(1); }
    int cap = 1024, n = 0; int *v = malloc(cap * 2 * sizeof(int));
    while (fscanf(f, "%d %d", &v[2 * n], &v[2 * n + 1]) == 2) { n++; if (n == cap) { cap *= 2; v = realloc(v, cap * 2 * sizeof(int)); } }
    fclose(f); *t = v; *k = n;
}
static void mkinv(int *t, int k, int **st, int **nn) {
    /* st[(a*2+x)] = start offset, lists stored after */
    int *cnt = calloc(k * 2 + 1, sizeof(int));
    for (int a = 0; a < k; a++) for (int x = 0; x < 2; x++) cnt[t[2 * a + x] * 2 + x + 1]++;
    for (int i = 0; i < k * 2; i++) cnt[i + 1] += cnt[i];
    int *lst = malloc((k * 2 + 1) * sizeof(int) + 2 * k * sizeof(int));
    int *pos = malloc(k * 2 * sizeof(int)); memcpy(pos, cnt, k * 2 * sizeof(int));
    int *data = malloc(2 * k * sizeof(int));
    for (int a = 0; a < k; a++) for (int x = 0; x < 2; x++) { int b = t[2 * a + x]; data[pos[b * 2 + x]++] = a; }
    *st = cnt; *nn = data; free(pos); free(lst);
}
static char *ctxL, *ctxR; static int CL = 0;
/* reachable (state, last CL cells) */
static void ctxreach(int *t, int k, char **out) {
    int W = 1 << CL; char *r = calloc((long)k * W, 1);
    int *qa = malloc((long)k * W * sizeof(int)), h = 0, tl = 0;
    r[0] = 1; qa[tl++] = 0;
    while (h < tl) { int v = qa[h++]; int a = v / W, w = v % W;
        for (int x = 0; x < 2; x++) { int a2 = t[2 * a + x], w2 = ((w << 1) | x) & (W - 1); int u = a2 * W + w2; if (!r[u]) { r[u] = 1; qa[tl++] = u; } } }
    *out = r; free(qa);
}
typedef struct { char q, s, lf, rf; char lc[16], rc[16]; } Mark;
static Mark marks[16]; static int nmarks;
static int ctxok(char *r, int a, const char *c) {
    int L = strlen(c); if (!L) return 1; int W = 1 << CL;
    for (int w = 0; w < W; w++) { if (!r[(long)a * W + w]) continue; int ok = 1;
        for (int i = 0; i < L; i++) if (((w >> i) & 1) != c[i] - '0') { ok = 0; break; }
        if (ok) return 1; }
    return 0;
}
#define NCLS ((long)KL * M * 2 * KR)
static inline long cid(int a, int q, int s, int b) { return (((long)a * M + q) * 2 + s) * KR + b; }
static int marked(int a, int q, int s, int b) {
    for (int i = 0; i < nmarks; i++) { Mark *m = &marks[i];
        if (m->q != q || m->s != s) continue;
        if (m->lf == 'b' && a != 0) continue; if (m->lf == 'n' && a == 0) continue;
        if (m->rf == 'b' && b != 0) continue; if (m->rf == 'n' && b == 0) continue;
        if (!ctxok(ctxL, a, m->lc) || !ctxok(ctxR, b, m->rc)) continue;
        return 1; }
    return 0;
}
static int succ(long c, long *out, int cap) {
    int b = c % KR; long r = c / KR; int s = r % 2; r /= 2; int q = r % M; int a = r / M;
    int nq = TQ[q][s]; if (nq < 0) return 0;
    int w = TW[q][s], k = 0;
    if (TD[q][s] > 0) { int na = TLt[2 * a + w];
        for (int x = 0; x < 2; x++) for (int i = invRs[b * 2 + x]; i < invRs[b * 2 + x + 1]; i++) { if (k < cap) out[k] = cid(na, nq, x, invRn[i]); k++; } }
    else { int nb = TRt[2 * b + w];
        for (int x = 0; x < 2; x++) for (int i = invLs[a * 2 + x]; i < invLs[a * 2 + x + 1]; i++) { if (k < cap) out[k] = cid(invLn[i], nq, x, nb); k++; } }
    return k;
}
int main(int argc, char **argv) {
    char *m = argv[1];
    for (int q = 0; q < 4; q++) for (int x = 0; x < 2; x++) { char *t = m + q * 7 + x * 3;
        if (t[0] == '-' || t[2] == 'Z') { TQ[q][x] = -1; continue; }
        TW[q][x] = t[0] - '0'; TD[q][x] = t[1] == 'R' ? 1 : -1; TQ[q][x] = t[2] - 'A'; }
    readt(argv[2], &TLt, &KL); readt(argv[3], &TRt, &KR);
    for (int pass = 0; pass < 2; pass++) { int *t = pass ? TRt : TLt, k = pass ? KR : KL;
        for (int a = 0; a < k; a++) for (int x = 0; x < 2; x++) if ((t[2 * a + x] == 0) != (a == 0 && x == 0)) { fprintf(stderr, "zeroIsBlank fails side %d state %d sym %d\n", pass, a, x); return 1; } }
    mkinv(TLt, KL, &invLs, &invLn); mkinv(TRt, KR, &invRs, &invRn);
    char spec[256]; strcpy(spec, argv[4]);
    for (char *tok = strtok(spec, ","); tok; tok = strtok(NULL, ",")) {
        Mark *mm = &marks[nmarks++]; mm->q = tok[0] - 'A'; mm->s = tok[1] - '0'; mm->lf = tok[2]; mm->rf = tok[3];
        char *p = tok + 4; char *dash = strchr(p, '/'); *dash = 0;
        strcpy(mm->lc, strcmp(p, "-") ? p : ""); strcpy(mm->rc, strcmp(dash + 1, "-") ? dash + 1 : "");
        if ((int)strlen(mm->lc) > CL) CL = strlen(mm->lc); if ((int)strlen(mm->rc) > CL) CL = strlen(mm->rc); }
    ctxreach(TLt, KL, &ctxL); ctxreach(TRt, KR, &ctxR);
    long N = NCLS; fprintf(stderr, "%d x %d side states, %ld classes\n", KL, KR, N);
    char *mk = malloc(N); long nm = 0;
    for (long c = 0; c < N; c++) { int b = c % KR; long r = c / KR; int s = r % 2; r /= 2; int q = r % M; int a = r / M; mk[c] = marked(a, q, s, b); nm += mk[c]; }
    fprintf(stderr, "%ld marked classes\n", nm);
    /* successor lists in CSR */
    long *off = malloc((N + 1) * 8); long tot = 0; long tmp[4096];
    for (long c = 0; c < N; c++) { off[c] = tot; tot += succ(c, tmp, 4096); } off[N] = tot;
    long *adj = malloc(tot * 8); for (long c = 0; c < N; c++) succ(c, adj + off[c], 1 << 30);
    fprintf(stderr, "%ld edges\n", tot);
    int32_t *idx = malloc(N * 4), *low = malloc(N * 4); long *comp = malloc(N * 8); char *onst = calloc(N, 1);
    for (long i = 0; i < N; i++) { idx[i] = -1; comp[i] = -1; }
    long *stk = malloc(N * 8), sp = 0, *cs = malloc(N * 8), csp = 0, *pos = malloc(N * 8);
    int32_t counter = 0; long ncomp = 0; int32_t *g = calloc(N, 4); int fail = 0; long failcomp = -1;
    for (long root = 0; root < N && !fail; root++) {
        if (idx[root] >= 0) continue;
        cs[csp++] = root; pos[root] = off[root]; idx[root] = low[root] = counter++; stk[sp++] = root; onst[root] = 1;
        while (csp) { long v = cs[csp - 1];
            if (pos[v] < off[v + 1]) { long w = adj[pos[v]++];
                if (idx[w] < 0) { idx[w] = low[w] = counter++; stk[sp++] = w; onst[w] = 1; pos[w] = off[w]; cs[csp++] = w; }
                else if (onst[w] && idx[w] < low[v]) low[v] = idx[w]; }
            else { csp--; if (csp) { long u = cs[csp - 1]; if (low[v] < low[u]) low[u] = low[v]; }
                if (low[v] == idx[v]) { long start = sp; while (stk[start - 1] != v) start--; start--;
                    long size = sp - start; int hasm = 0, self = 0; int32_t best = 0;
                    for (long i = start; i < sp; i++) { onst[stk[i]] = 0; comp[stk[i]] = ncomp; }
                    for (long i = start; i < sp; i++) { long x = stk[i]; hasm |= mk[x];
                        for (long j = off[x]; j < off[x + 1]; j++) { long y = adj[j]; if (comp[y] == ncomp) { if (y == x) self = 1; } else if (g[y] > best) best = g[y]; } }
                    if (hasm && (size > 1 || self)) { fail = 1; failcomp = ncomp; }
                    for (long i = start; i < sp; i++) g[stk[i]] = best + (size == 1 ? mk[stk[i]] : 0);
                    sp = start; ncomp++; } } } }
    if (fail) {
        long m0 = -1; for (long c = 0; c < N; c++) if (comp[c] == failcomp && mk[c]) { m0 = c; break; }
        long *par = malloc(N * 8); for (long i = 0; i < N; i++) par[i] = -2;
        long *qu = malloc(N * 8), qh = 0, qt = 0, hit = -1; qu[qt++] = m0; par[m0] = -1;
        while (qh < qt && hit < 0) { long v = qu[qh++]; for (long j = off[v]; j < off[v + 1]; j++) { long y = adj[j]; if (comp[y] != failcomp) continue; if (y == m0) { hit = v; break; } if (par[y] == -2) { par[y] = v; qu[qt++] = y; } } }
        long *path = malloc(N * 8); long pl = 0; for (long v = hit; v != -1; v = par[v]) path[pl++] = v;
        printf("CYCLE length %ld through a marked class\n", pl);
        for (long i = pl - 1; i >= 0; i--) { long c = path[i]; int b = c % KR; long r = c / KR; int s = r % 2; r /= 2; int q = r % M; int a = r / M;
            printf("  L%d [%c%d] R%d%s\n", a, 'A' + q, s, b, mk[c] ? "  *" : ""); }
        return 2; }
    int32_t mx = 0; for (long c = 0; c < N; c++) if (g[c] > mx) mx = g[c];
    printf("OK g at most %d\n", mx);
    if (argc > 5) { char fn[512]; FILE *f;
        sprintf(fn, "%s.g", argv[5]); f = fopen(fn, "w"); for (long c = 0; c < N; c++) fprintf(f, "%d\n", g[c]); fclose(f);
        sprintf(fn, "%s.M", argv[5]); f = fopen(fn, "w"); for (long c = 0; c < N; c++) fputc('0' + mk[c], f); fputc('\n', f); fclose(f); }
    return 0;
}
