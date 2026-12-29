// exact tails: the least set of words of up to L cells holding blank, closed under visits (result
// of at most L cells kept) and suffixes. Words: bit i = cell i (cell 0 the top), length = extent.
// usage: closure SPEC(mirrored already, visits go left) L STEPS OUT
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef unsigned __int128 u128;
static int W[4][2], MV[4][2], NX[4][2], HALT[4][2], m;
static int lent[4], nlent = 0, lf[4];
static int L; static long STEPS;
// hash set of (word) where word encodes length implicitly by extent (trailing zeros dropped)
static uint64_t *tab; static uint64_t cap, cnt;
static uint64_t hsh(uint64_t x) { x ^= x >> 33; x *= 0xff51afd7ed558ccdULL; x ^= x >> 33; x *= 0xc4ceb9fe1a85ec53ULL; x ^= x >> 33; return x; }
static uint64_t *queue; static uint64_t qh = 0, qt = 0, qcap;
static int insert(uint64_t w) {
    uint64_t key = w + 1; // 0 = empty slot
    uint64_t i = hsh(key) & (cap - 1);
    while (tab[i]) { if (tab[i] == key) return 0; i = (i + 1) & (cap - 1); }
    tab[i] = key; cnt++;
    if (qt >= qcap) { qcap *= 2; queue = realloc(queue, qcap * 8); }
    queue[qt++] = w;
    if (cnt * 2 > cap) {
        uint64_t oc = cap; uint64_t *ot = tab; cap *= 2; tab = calloc(cap, 8);
        for (uint64_t j = 0; j < oc; j++) if (ot[j]) { uint64_t k = hsh(ot[j]) & (cap - 1); while (tab[k]) k = (k + 1) & (cap - 1); tab[k] = ot[j]; }
        free(ot);
    }
    return 1;
}
static int extw(uint64_t w) { int k = 0; while (w) { k++; w >>= 1; } return k; }
static int left_forever(int q) {
    int seen = 0;
    while (!(seen >> q & 1)) { seen |= 1 << q; if (HALT[q][0] || MV[q][0] != 1) return 0; q = NX[q][0]; }
    return 1;
}
#define TMAX 4096
static unsigned char tape[TMAX];
// returns 1 and sets *out if the visit comes back with a word of at most L cells
static int visit(uint64_t w, int q, uint64_t *out) {
    int n = extw(w);
    int hi = n; // cells at >= hi are blank
    for (int i = 0; i < n; i++) tape[i] = (w >> i) & 1;
    memset(tape + n, 0, 64);
    int pos = 0;
    for (long s = 0; s < STEPS; s++) {
        if (pos >= hi && lf[q]) return 0;   // a fresh blank, everything deeper blank: escape
        int x = tape[pos];
        if (HALT[q][x]) return 0;
        tape[pos] = W[q][x];
        if (pos >= hi) { hi = pos + 1; if (hi + 64 >= TMAX) return 0; tape[hi] = 0; }
        int mv = MV[q][x]; q = NX[q][x];
        if (mv == 1) pos++;
        else { pos--; if (pos < 0) {
            int e = hi; while (e > 0 && tape[e - 1] == 0) e--;
            if (e > L) return 0;
            uint64_t r = 0; for (int i = 0; i < e; i++) if (tape[i]) r |= 1ULL << i;
            *out = r; return 1; } }
    }
    return 0;
}
int main(int argc, char **argv) {
    char *spec = argv[1]; L = atoi(argv[2]); STEPS = atol(argv[3]);
    m = (strlen(spec) + 1) / 7;
    for (int q = 0; q < m; q++) for (int s = 0; s < 2; s++) {
        char *c = spec + 7 * q + 3 * s;
        if (c[0] == '-') { HALT[q][s] = 1; continue; }
        W[q][s] = c[0] - '0'; MV[q][s] = c[1] == 'L' ? 1 : -1; NX[q][s] = c[2] - 'A';
    }
    int isl[4] = {0};
    for (int q = 0; q < m; q++) for (int s = 0; s < 2; s++) if (!HALT[q][s] && MV[q][s] == 1) isl[NX[q][s]] = 1;
    for (int q = 0; q < m; q++) { if (isl[q]) lent[nlent++] = q; lf[q] = left_forever(q); }
    cap = 1 << 20; tab = calloc(cap, 8); qcap = 1 << 20; queue = malloc(qcap * 8);
    insert(0);
    while (qh < qt) {
        uint64_t u = queue[qh++];
        for (int i = 0; i < nlent; i++) {
            uint64_t v;
            if (visit(u, lent[i], &v)) {
                while (1) { insert(v); if (!v) break; v >>= 1; }
            }
        }
    }
    FILE *f = fopen(argv[4], "w");
    for (uint64_t j = 0; j < qt; j++) fprintf(f, "%llx\n", (unsigned long long)queue[j]);
    fclose(f);
    long c[65] = {0}; for (uint64_t j = 0; j < qt; j++) c[extw(queue[j])]++;
    for (int k = 0; k <= L; k++) printf("%ld ", c[k]); printf("\n");
    return 0;
}
