/* Bit-parallel Rule 110 on a window of 64-bit words, with one guard bit per
 * step on each side.
 *
 * Cell x0 + 64 k + b is bit b of w[k] (bit 0 = leftmost). One step:
 *     new = (c ^ r) | (c & ~l)
 * (Rule 110: 0 -> 1 where the right neighbour is 1; 1 -> 0 where both
 * neighbours are 1.) lg[s] and rg[s] are the cells just outside the window
 * at step s (left of cell x0, right of the last cell), so a window whose
 * outside is a known background (Cook's left and right sides translate rigidly)
 * is simulated exactly.
 *
 * Build: cc -O3 -march=native -shared -fPIC -o libr110.so r110.c
 */
#include <stdint.h>
#include <stddef.h>

void r110_run(uint64_t *w, size_t nw, size_t nsteps,
              const uint8_t *lg, const uint8_t *rg)
{
    for (size_t s = 0; s < nsteps; s++) {
        uint64_t prev = lg[s] ? 1ULL : 0ULL;  /* bit 63 of the virtual w[-1] */
        prev <<= 63;
        for (size_t k = 0; k < nw; k++) {
            uint64_t c = w[k];
            uint64_t l = (c << 1) | (prev >> 63);
            uint64_t nx = (k + 1 < nw) ? w[k + 1] : (rg[s] ? 1ULL : 0ULL);
            uint64_t r = (c >> 1) | (nx << 63);
            prev = c;
            w[k] = (c ^ r) | (c & ~l);
        }
    }
}

/* Same, recording every `every`-th row (after the step) into out
 * (nw words each); returns the number of rows written. */
size_t r110_run_rec(uint64_t *w, size_t nw, size_t nsteps,
                    const uint8_t *lg, const uint8_t *rg,
                    uint64_t *out, size_t every)
{
    size_t n = 0;
    for (size_t s = 0; s < nsteps; s++) {
        uint64_t prev = (lg[s] ? 1ULL : 0ULL) << 63;
        for (size_t k = 0; k < nw; k++) {
            uint64_t c = w[k];
            uint64_t l = (c << 1) | (prev >> 63);
            uint64_t nx = (k + 1 < nw) ? w[k + 1] : (rg[s] ? 1ULL : 0ULL);
            uint64_t r = (c >> 1) | (nx << 63);
            prev = c;
            w[k] = (c ^ r) | (c & ~l);
        }
        if ((s + 1) % every == 0) {
            for (size_t k = 0; k < nw; k++) out[n * nw + k] = w[k];
            n++;
        }
    }
    return n;
}
