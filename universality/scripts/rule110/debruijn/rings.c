/* rings.c: every ring of S cells invariant under a glider period (gp, gd)
 * and under (P, 0), up to rotation and time phase; these are all the
 * streams of that glider family a period-(P, 0) stationary gun could emit
 * (compact packings such as (0111)^k included, not only single gliders in
 * ether).
 *
 * The (gp, gd) window diagram (nodes 2 gp cells) has one strongly connected
 * component besides the all-zero node, and it holds ether: for (3, 2) it
 * has 26 nodes, for (4, -2) 40 (dbd's notes).  Rings are closed walks of
 * length S in it; each is checked for (P, 0) by simulating P steps on the
 * ring, reduced to its least rotation, and to the least rotation over its
 * time orbit (the ring evolved 0 .. P - 1 steps), so one ring per stream.
 *
 *   rings gp gd P S        prints one line per stream: the ring's cells
 *
 * S <= 128.  Build: clang -O3 -march=native -o rings rings.c
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef unsigned __int128 R;
static int GP, GD, P, S, n;
static R SM;

static inline R rotl(R x, int k) { k %= S; if (!k) return x; return ((x << k) | (x >> (S - k))) & SM; }
static inline R stepr(R x) {
    /* cell i: left x[i-1], centre x[i], right x[i+1]; bit i = cell i */
    R l = rotl(x, 1);          /* l[i] = x[i-1] */
    R r = rotl(x, S - 1);      /* r[i] = x[i+1] */
    return (x | r) & ~(l & x & r) & SM;
}
static R canon_rot(R x) {
    R best = x;
    for (int k = 1; k < S; k++) { R y = rotl(x, k); if (y < best) best = y; }
    return best;
}

/* hash set of canonical rings */
static R *hs; static uint8_t *ho; static uint64_t hsz = 1 << 22, hn = 0;
static int hadd(R x) {
    uint64_t h = (uint64_t)(x ^ (x >> 64)) * 0x9e3779b97f4a7c15ULL;
    uint64_t i = h & (hsz - 1);
    while (ho[i]) { if (hs[i] == x) return 0; i = (i + 1) & (hsz - 1); }
    hs[i] = x; ho[i] = 1; hn++;
    if (hn * 2 > hsz) { fprintf(stderr, "ring set full\n"); exit(2); }
    return 1;
}

int main(int argc, char **argv) {
    if (argc < 5) { fprintf(stderr, "usage: rings gp gd P S\n"); return 1; }
    GP = atoi(argv[1]); GD = atoi(argv[2]); P = atoi(argv[3]); S = atoi(argv[4]);
    if (S > 128 || S < 2) return 1;
    SM = S == 128 ? ~(R)0 : (((R)1 << S) - 1);
    n = 2 * GP;
    int L = n + 1, NN = 1 << n;
    /* edges of the (gp, gd) diagram */
    int *succ = malloc(sizeof(int) * NN * 2), *ns = calloc(NN, sizeof(int));
    for (int w = 0; w < (1 << L); w++) {
        int x = w;
        for (int k = 0; k < GP; k++) { int b = x >> 1, c = x >> 2; x = (b | c) & ~(x & b & c); }
        if ((x & 1) == ((w >> (GP - GD)) & 1)) { int u = w & (NN - 1); succ[2 * u + ns[u]++] = w >> 1; }
    }
    /* essential part: prune nodes without in- or out-edges, repeatedly */
    uint8_t *alive = malloc(NN);
    memset(alive, 1, NN);
    for (int changed = 1; changed;) {
        changed = 0;
        int *indeg = calloc(NN, sizeof(int));
        for (int u = 0; u < NN; u++) if (alive[u]) for (int j = 0; j < ns[u]; j++) if (alive[succ[2 * u + j]]) indeg[succ[2 * u + j]]++;
        for (int u = 0; u < NN; u++) if (alive[u]) {
            int od = 0;
            for (int j = 0; j < ns[u]; j++) if (alive[succ[2 * u + j]]) od++;
            if (!od || !indeg[u]) { alive[u] = 0; changed = 1; }
        }
        free(indeg);
    }
    alive[0] = 0;   /* the all-zero node: its own component */
    /* reach[k][u][v] would be big; instead prune walks by "can return to
       the start within the remaining steps" using distance-to-start */
    hs = malloc(sizeof(R) * hsz); ho = calloc(hsz, 1);
    uint64_t walks = 0, found = 0;
    int *dist = malloc(sizeof(int) * NN);
    int *stk = malloc(sizeof(int) * (S + 2)), *br = malloc(sizeof(int) * (S + 2));
    for (int start = 0; start < NN; start++) {
        if (!alive[start]) continue;
        /* BFS distances to start (reverse edges) */
        for (int u = 0; u < NN; u++) dist[u] = 1 << 30;
        dist[start] = 0;
        for (int changed = 1; changed;) {
            changed = 0;
            for (int u = 0; u < NN; u++) if (alive[u]) for (int j = 0; j < ns[u]; j++) {
                int v = succ[2 * u + j];
                if (alive[v] && dist[v] + 1 < dist[u]) { dist[u] = dist[v] + 1; changed = 1; }
            }
        }
        /* walks of length S from start back to start; cells: the walk's
           ring is the sequence of the nodes' first cells */
        int sp = 0;
        stk[0] = start; br[0] = 0; sp = 1;
        while (sp) {
            int u = stk[sp - 1];
            if (sp - 1 == S) {
                if (u == start) {
                    walks++;
                    R ring = 0;
                    for (int k = 0; k < S; k++) if (stk[k] & 1) ring |= (R)1 << k;
                    /* (P, 0) */
                    R y = ring;
                    for (int t = 0; t < P; t++) y = stepr(y);
                    if (y == ring) {
                        R best = canon_rot(ring), z = ring;
                        for (int t = 1; t < P; t++) { z = stepr(z); R c = canon_rot(z); if (c < best) best = c; }
                        if (hadd(best)) {
                            found++;
                            for (int k = 0; k < S; k++) putchar('0' + (int)((best >> k) & 1));
                            putchar('\n');
                        }
                    }
                }
                sp--;
                continue;
            }
            if (br[sp - 1] >= ns[u]) { sp--; continue; }
            int v = succ[2 * u + br[sp - 1]++];
            if (!alive[v] || dist[v] > S - sp) continue;
            stk[sp] = v; br[sp] = 0; sp++;
        }
    }
    fprintf(stderr, "rings gp=%d gd=%d P=%d S=%d: %llu closed walks, %llu streams\n",
            GP, GD, P, S, (unsigned long long)walks, (unsigned long long)found);
    return 0;
}
