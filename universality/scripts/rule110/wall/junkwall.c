/* Random junk next to Rule 110's right wall, in C.
 * Row: forced ether on the far left, then ether, then J random cells, then
 * a 1 (the wall cell); zeros to the right.  Bit 0 of word 0 is the wall
 * cell; bit b is the cell b to its left.  After T steps the window of WIN
 * cells next to the wall is tested for its period over the last HIST steps;
 * period 7 means the wall went quiet (W, maybe with parked C's).  Seeds whose
 * window has another period, or none, are printed as
 *   seed J period cells(left to right)
 * so they can be replayed in Python (gunlook.py).
 * Usage: junkwall SEED0 NSEEDS J T [ETHERPHASE or -1 for random] [T2]
 * With T2, a seed that is not quiet at T is rerun to T2 and printed only if
 * it is still not quiet (slow F's leaving the window are the usual reason).
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

#define NW 64               /* 4096 cells: room for T2 = 30000 is not needed, the left end is forced ether */
#define WINW 8              /* 512-cell window */
#define HIST 1500
#define FORCE 64            /* forced ether cells at the left end */

static const int ETHER[14] = {0,0,0,1,0,0,1,1,0,1,1,1,1,1};

static uint64_t rng_s;
static inline uint64_t rnd(void) {      /* splitmix64 */
    uint64_t z = (rng_s += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static inline int getb(const uint64_t *x, int b) { return (x[b >> 6] >> (b & 63)) & 1; }
static inline void setb(uint64_t *x, int b, int v) {
    if (v) x[b >> 6] |= 1ULL << (b & 63); else x[b >> 6] &= ~(1ULL << (b & 63));
}

/* new = (q ^ r) | (q & ~p); p = left neighbour = bit b+1, r = right = bit b-1 */
static void step(uint64_t *x) {
    uint64_t y[NW];
    for (int i = 0; i < NW; i++) {
        uint64_t q = x[i];
        uint64_t p = (q >> 1) | (i + 1 < NW ? x[i + 1] << 63 : 0);
        uint64_t r = (q << 1) | (i > 0 ? x[i - 1] >> 63 : 0);
        y[i] = (q ^ r) | (q & ~p);
    }
    memcpy(x, y, sizeof y);
}

static uint64_t hist[HIST][WINW];

static int run(uint64_t sd, int J, int T, int fixph, int *php, char *cells) {
    int N = NW * 64;
    rng_s = sd * 0x2545F4914F6CDD1DULL + 12345;
    uint64_t x[NW]; memset(x, 0, sizeof x);
    int ph = fixph >= 0 ? fixph : (int)(rnd() % 14);
    *php = ph;
    setb(x, 0, 1);
    for (int k = 0; k < J; k++) { int v = rnd() & 1; setb(x, 1 + k, v); cells[J - 1 - k] = v ? '1' : '0'; }
    cells[J] = '1'; cells[J + 1] = 0;
    for (int b = J + 1; b < N; b++) setb(x, b, ETHER[(((ph - (b - J - 1)) % 14) + 14) % 14]);
    uint64_t frow[7];
    uint64_t e[NW]; memset(e, 0, sizeof e);
    for (int b = 0; b < N; b++) setb(e, b, ETHER[(((ph - (b - J - 1)) % 14) + 14) % 14]);
    for (int t = 0; t < 7; t++) { frow[t] = e[NW - 1]; step(e); }
    for (int t = 1; t <= T; t++) {
        step(x);
        x[NW - 1] = frow[t % 7];
        if (t > T - HIST) memcpy(hist[t - (T - HIST) - 1], x, WINW * 8);
    }
    for (int p = 1; p <= 700; p++) {
        int ok = 1;
        for (int i = 0; i < p && ok; i++)
            if (memcmp(hist[HIST - 1 - i], hist[HIST - 1 - i - p], WINW * 8)) ok = 0;
        if (ok) return p;
    }
    return -1;
}

int main(int argc, char **argv) {
    uint64_t seed0 = strtoull(argv[1], 0, 10);
    long nseeds = atol(argv[2]);
    int J = atoi(argv[3]), T = atoi(argv[4]);
    int fixph = argc > 5 ? atoi(argv[5]) : -1;
    int T2 = argc > 6 ? atoi(argv[6]) : 0;
    long quiet = 0, odd = 0, late = 0, cook = 0;
    char cells[600];
    for (long s = 0; s < nseeds; s++) {
        uint64_t sd = seed0 + s;
        int ph;
        int per = run(sd, J, T, fixph, &ph, cells);
        if (per == 7) { quiet++; continue; }
        if (per > 0 && per % 107 == 0) {   /* Cook's gun walking off: its A train */
            cook++;
            printf("%llu %d %d %d %s cook\n", (unsigned long long)sd, J, ph, per, cells);
            continue;
        }
        if (T2) {
            int per2 = run(sd, J, T2, fixph, &ph, cells);
            if (per2 == 7) { late++; continue; }
            per = per2;
        }
        odd++;
        printf("%llu %d %d %d %s\n", (unsigned long long)sd, J, ph, per, cells);
        fflush(stdout);
    }
    fprintf(stderr, "seeds %ld quiet %ld late-quiet %ld cook %ld other %ld\n", nseeds, quiet, late, cook, odd);
    return 0;
}
