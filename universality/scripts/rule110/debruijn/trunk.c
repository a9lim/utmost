/* trunk.c: below one node of the (p, d) diagram (forward, rightward), the
 * tree level by level with no visited set, tracking for every node its
 * ancestor at level L1; at level L2 print the distinct ancestors that still
 * have descendants.  Finds the few long-lived paths ("trunks", e.g. a cycle
 * of another periodic background) under a tree whose width is otherwise
 * short-lived bushes.
 *
 *   trunk p d NODE L1 L2 [--threads T]       (p <= 32)
 *
 * With --path H: follow the trunk itself.  Parent links (and the new cell)
 * are kept for the last H levels; at level l + H every node descends from
 * the trunk node of level l when bushes die within H levels, which is
 * checked on a sample of the level.  Prints the trunk's cells from NODE
 * until it returns to NODE (a cycle: a periodic row of that spatial
 * period) or level L2.
 * Build: clang -O3 -march=native -o trunk trunk.c
 */
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef uint64_t K;
typedef unsigned __int128 W;
static int P, D, N;
static inline int fp_ok(W w) {
    W x = w;
    for (int k = 0; k < P; k++) { W b = x >> 1, c = x >> 2; x = (b | c) & ~(x & b & c); }
    return (int)(x & 1) == (int)((w >> (P - D)) & 1);
}
static K *fr, *nx; static uint32_t *fo, *no; static int pathmode; static uint64_t frn; static _Atomic uint64_t fri, nxn;
static void *work(void *a) {
    (void)a;
    for (;;) {
        uint64_t s = atomic_fetch_add(&fri, 4096);
        if (s >= frn) break;
        uint64_t e = s + 4096 < frn ? s + 4096 : frn;
        K kb[8192]; uint32_t ob[8192]; int bn = 0;
        for (uint64_t i = s; i < e; i++)
            for (int b = 0; b < 2; b++) {
                W w = (W)fr[i] | ((W)b << N);
                if (fp_ok(w)) { kb[bn] = (K)(w >> 1); ob[bn] = pathmode ? ((uint32_t)i | ((uint32_t)b << 31)) : fo[i]; bn++; }
            }
        uint64_t at = atomic_fetch_add(&nxn, bn);
        memcpy(nx + at, kb, sizeof(K) * bn); memcpy(no + at, ob, 4 * bn);
    }
    return NULL;
}
static void pr(K k) { for (int j = 0; j < N; j++) putchar('0' + (int)((k >> j) & 1)); }
int main(int argc, char **argv) {
    P = atoi(argv[1]); D = atoi(argv[2]); N = 2 * P;
    const char *s = argv[3]; int L1 = atoi(argv[4]), L2 = atoi(argv[5]), T = 8;
    for (int i = 6; i < argc; i++) if (!strcmp(argv[i], "--threads")) T = atoi(argv[++i]);
    int H = 0;
    for (int i = 6; i < argc; i++) if (!strcmp(argv[i], "--path")) H = atoi(argv[++i]);
    K u = 0; for (int j = 0; j < N; j++) if (s[j] == '1') u |= (K)1 << j;
    if (H) {
        pathmode = 1;
        uint32_t **par = calloc(L2 + 2, sizeof(uint32_t *));
        uint64_t *cnt = calloc(L2 + 2, sizeof(uint64_t));
        fr = malloc(8); fr[0] = u; frn = 1; fo = malloc(4);
        K tk = u;                      /* trunk node at level l */
        int l = 0, steps = 0;
        char *cells = malloc(L2 + N + 8);
        for (int j = 0; j < N; j++) cells[j] = s[j];
        int nc = N;
        for (int L = 0; L < L2 && frn; L++) {
            nx = malloc(sizeof(K) * 2 * frn + 16); no = malloc(4 * 2 * frn + 16);
            atomic_store(&fri, 0); atomic_store(&nxn, 0);
            pthread_t th[64];
            for (int t = 0; t < T; t++) pthread_create(&th[t], NULL, work, NULL);
            for (int t = 0; t < T; t++) pthread_join(th[t], NULL);
            free(fr); free(fo); fr = nx; frn = atomic_load(&nxn);
            par[L + 1] = no; cnt[L + 1] = frn; fo = malloc(4);   /* fo unused in path mode */
            if (L + 1 >= H && frn) {
                /* level m = L + 1 - H: ancestors of sampled level-(L+1) nodes */
                int m = L + 1 - H;
                uint32_t anc = 0; int first = 1, agree = 1, bit = 0;
                for (int q = 0; q < 64; q++) {
                    uint64_t idx = (uint64_t)q * (frn / 64 + 1);
                    if (idx >= frn) break;
                    uint32_t x = (uint32_t)idx, b = 0;
                    for (int lv = L + 1; lv > m; lv--) { b = par[lv][x] >> 31; x = par[lv][x] & 0x7fffffffu; }
                    /* x: index at level m - 1 ... no: the loop stops at level m's parent link */
                    if (first) { anc = x; bit = (int)b; first = 0; } else if (x != anc || (int)b != bit) agree = 0;
                }
                if (!agree) { printf("bushes outlive H = %d at level %d: no single trunk\n", H, m); return 1; }
                /* anc indexes level m - 1 (the trunk node there), bit is the cell added at level m */
                K nt = (tk >> 1) | ((K)bit << (N - 1));
                tk = nt; steps++;
                cells[nc++] = '0' + bit;
                free(par[m]); par[m] = NULL;
                if (tk == u) {
                    cells[nc] = 0;
                    printf("CYCLE the trunk returns to the start node after %d steps\nCELLS %s\n", steps, cells);
                    return 0;
                }
                if (steps % 100 == 0) { fprintf(stderr, "trunk step %d (level %d, width %llu)\n", steps, L + 1, (unsigned long long)frn); }
            }
        }
        cells[nc] = 0;
        printf("NOCYCLE after %d trunk steps (tree width %llu)\nCELLS %s\n", steps, (unsigned long long)frn, cells);
        (void)l;
        return 0;
    }
    fr = malloc(8); fo = malloc(4); fr[0] = u; fo[0] = 0; frn = 1;
    K *lvl1 = NULL; uint64_t n1 = 0;
    for (int L = 0; L < L2 && frn; L++) {
        if (L == L1) {
            lvl1 = malloc(sizeof(K) * frn); memcpy(lvl1, fr, sizeof(K) * frn); n1 = frn;
            for (uint64_t i = 0; i < frn; i++) fo[i] = (uint32_t)i;
        }
        nx = malloc(sizeof(K) * 2 * frn + 16); no = malloc(4 * 2 * frn + 16);
        atomic_store(&fri, 0); atomic_store(&nxn, 0);
        pthread_t th[64];
        for (int t = 0; t < T; t++) pthread_create(&th[t], NULL, work, NULL);
        for (int t = 0; t < T; t++) pthread_join(th[t], NULL);
        free(fr); free(fo); fr = nx; fo = no; frn = atomic_load(&nxn);
        if ((L + 1) % 100 == 0) fprintf(stderr, "level %d: %llu\n", L + 1, (unsigned long long)frn);
    }
    if (!lvl1) { printf("the tree ends before level %d\n", L1); return 0; }
    uint8_t *mark = calloc(n1, 1);
    uint64_t live = 0;
    for (uint64_t i = 0; i < frn; i++) if (!mark[fo[i]]) { mark[fo[i]] = 1; live++; }
    printf("level %d: %llu nodes; level %d: %llu nodes, descending from %llu of the level-%d nodes\n", L1,
           (unsigned long long)n1, L2, (unsigned long long)frn, (unsigned long long)live, L1);
    int shown = 0;
    for (uint64_t i = 0; i < n1 && shown < 40; i++) if (mark[i]) { printf("ANCESTOR "); pr(lvl1[i]); putchar('\n'); shown++; }
    return 0;
}
