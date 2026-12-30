// Nerode rows for a reverse DFA: row(w) = for every prefix v (|v| <= J) and left-entered q,
// the visit from q on v.w: return state + growth (capped), H, E, or ?.
// usage: ner SPEC(mirrored, visits go left: 8 entries "wdq" per state-symbol) N J mode
// mode 0: (ret, growth); mode 1: ret only; mode 2: growth only (incl H/E)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
int W[8], Dd[8], Q[8], H[8]; int m;
int lf[4];
static int tape[4096];
int visit(int q, int *w, int n, int *outlen) {
    int ext = n; while (ext && w[ext-1]==0) ext--;
    for (int i = 0; i < n; i++) tape[i] = w[i];
    for (int i = n; i < 4096; i++) tape[i] = 0;
    int pos = 0; long steps = 0; int mx = ext;
    while (steps++ < 200000) {
        if (pos >= mx && lf[q]) return -2; // escape
        if (pos >= 4000) return -3;
        int s = tape[pos]; int k = q*2+s;
        if (H[k]) return -1;
        tape[pos] = W[k];
        if (W[k] && pos >= mx) mx = pos+1;
        pos += Dd[k]; q = Q[k];
        if (pos < 0) {
            int e = mx; while (e && tape[e-1]==0) e--;
            *outlen = e; return q;
        }
    }
    return -3;
}
int ONLYQ = -1; int TD[32][2]; int nTD = 0; int TR[32];
int cls(int *w, int n) { int l = 0; for (int i = n-1; i >= 0; i--) l = TD[l][w[i]]; return l; }
int main(int argc, char **argv) { if (argc > 5) ONLYQ = atoi(argv[5]);
    if (argc > 7) { char *p = argv[6]; while (*p) { TD[nTD][0] = strtol(p, &p, 10); p++; TD[nTD][1] = strtol(p, &p, 10); nTD++; if (*p) p++; }
        char *r = argv[7]; while (*r) { TR[strtol(r, &r, 10)] = 1; if (*r) r++; } }
    else { nTD = 2; TD[0][0]=0; TD[0][1]=1; TD[1][0]=1; TD[1][1]=1; TR[0]=TR[1]=1; }
    // spec like 0RA0RB_1LB0LC_0LD---_1RA1LA (already mirrored so that L = deeper)
    char *sp = argv[1]; int N = atoi(argv[2]), J = atoi(argv[3]), mode = atoi(argv[4]);
    m = (strlen(sp)+1)/7;
    for (int q = 0; q < m; q++) for (int s = 0; s < 2; s++) {
        char *e = sp + q*7 + s*3; int k = q*2+s;
        if (e[0]=='-') { H[k]=1; continue; }
        W[k] = e[0]-'0'; Dd[k] = e[1]=='L' ? 1 : -1; Q[k] = e[2]-'A';
    }
    // left forever on blanks: from q on blank, moving L always, cycle of states
    for (int q = 0; q < m; q++) {
        int c = q, ok = 1; for (int i = 0; i < 8; i++) { int k = c*2; if (H[k] || Dd[k] != 1) { ok = 0; break; } c = Q[k]; }
        lf[q] = ok;
    }
    int ent[8], ne = 0; for (int q = 0; q < m; q++) { int e = 0; for (int k = 0; k < 2*m; k++) if (!H[k] && Dd[k]==1 && Q[k]==q) e = 1; if (e) ent[ne++] = q; }
    // rows: hash table of signatures
    int npre = (1 << (J+1)) - 1; // prefixes of length 0..J
    int rowlen = npre * ne;
    int maxrows = 1<<20;
    uint64_t *hs = calloc(maxrows*2, 8); int nrows = 0;
    int w[64], vw[128];
    for (int n = 0; n <= N; n++) {
        long cnt = 0; int newr = 0;
        long total = n == 0 ? 1 : (1L << (n-1));
        for (long code = 0; code < total; code++) {
            // word of extent n: last cell 1
            for (int i = 0; i < n; i++) w[i] = (i == n-1) ? 1 : (code >> i) & 1;
            if (!TR[cls(w, n)]) continue;
            uint64_t h = 1469598103934665603ULL;
            for (int L = 0; L <= J; L++) for (int vc = 0; vc < (1<<L); vc++) {
                for (int i = 0; i < L; i++) vw[i] = (vc >> i) & 1;
                for (int i = 0; i < n; i++) vw[L+i] = w[i];
                int len0 = L + n; int e0 = len0; while (e0 && vw[e0-1]==0) e0--;
                if (!TR[cls(vw, len0)]) { h = (h ^ 99) * 1099511628211ULL; continue; }
                for (int a = 0; a < ne; a++) { if (ONLYQ >= 0 && ent[a] != ONLYQ) continue;
                    int ol = 0; int r = visit(ent[a], vw, len0, &ol);
                    int g = r >= 0 ? ol - e0 : 0; if (g > 3) g = 3; if (g < -1) g = -1;
                    int val;
                    if (mode == 0) val = r >= 0 ? 16 + r*8 + (g+1) : r;
                    else if (mode == 1) val = r;
                    else val = r >= 0 ? 16 + (g+1) : r;
                    h = (h ^ (uint64_t)(val + 7)) * 1099511628211ULL;
                }
            }
            // insert
            uint64_t idx = h % (maxrows*2);
            while (hs[idx] && hs[idx] != h) idx = (idx+1) % (maxrows*2);
            if (!hs[idx]) { hs[idx] = h; nrows++; newr++; if (n >= N-2) { printf("  new "); for (int i = 0; i < n; i++) printf("%d", w[i]); printf("\n"); } }
            cnt++;
        }
        printf("n=%d words=%ld rows=%d new=%d\n", n, cnt, nrows, newr); fflush(stdout);
    }
}
