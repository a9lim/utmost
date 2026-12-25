/* Slowest settling start and largest crossing count, by span.

   cc -O2 -o cross cross.c && ./cross SPEC MAXSPAN [last|first]

   With `last` the head starts on the last cell of the support (a blank right
   half-tape), with `first` on the first.

   For every start configuration of each span (support exactly the span, head
   inside it), run until a halt or until the head is 4 cells left of every
   cell that was ever nonzero (which for the three zigzag machines means the
   run has entered the closed set, since their closed sets are "blank left
   half-tape, about to run left").  Reports the slowest run and the largest
   number of times one boundary between two cells is crossed. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define W 4096
static int wr[2][3], mv[2][3], nx[2][3], hl[2][3];

static void parse(const char *s) {
    for (int q = 0; q < 2; q++)
        for (int x = 0; x < 3; x++) {
            const char *c = s + q * 10 + x * 3;
            if (c[0] == '-') { hl[q][x] = 1; continue; }
            wr[q][x] = c[0] - '0'; mv[q][x] = c[1] == 'R' ? 1 : -1; nx[q][x] = c[2] - 'A';
        }
}

static unsigned char tape[W];
static unsigned short cr[W];

/* returns steps; *fate 0 halt 1 left 2 cap; *maxc largest crossing count */
static long run(int q, const unsigned char *cells, int span, int head, int *fate, int *maxc, long cap) {
    memset(tape, 0, W); memset(cr, 0, sizeof cr);
    int base = W / 2;
    memcpy(tape + base, cells, span);
    int pos = base + head, lo = base;
    long steps = 0; *maxc = 0;
    while (steps < cap) {
        int s = tape[pos];
        if (hl[q][s]) { *fate = 0; return steps + 1; }
        tape[pos] = wr[q][s];
        int b = mv[q][s] > 0 ? pos : pos - 1; /* boundary to the right of cell b */
        if (++cr[b] > *maxc) *maxc = cr[b];
        pos += mv[q][s]; q = nx[q][s]; steps++;
        if (pos < lo - 4) { *fate = 1; return steps; }
        if (pos < 8 || pos > W - 8) break;
    }
    *fate = 2; return steps;
}

int main(int argc, char **argv) {
    parse(argv[1]);
    int maxspan = atoi(argv[2]);
    int only = argc > 3 ? (argv[3][0] == 'l' ? 1 : 2) : 0;
    for (int span = 1; span <= maxspan; span++) {
        unsigned char cells[32];
        long total = 1; for (int i = 0; i < span; i++) total *= 3;
        long best = 0, bestc = 0, capped = 0; char bs[64] = "", bc[64] = "";
        for (long code = 0; code < total; code++) {
            long c = code;
            for (int i = 0; i < span; i++) { cells[i] = c % 3; c /= 3; }
            if (span > 1 && cells[0] == 0) continue;
            for (int head = 0; head < span; head++) {
                if (head < span - 1 && cells[span - 1] == 0) continue;
                if ((only == 1 && head != span - 1) || (only == 2 && head != 0)) continue;
                for (int q = 0; q < 2; q++) {
                    int fate, maxc;
                    long st = run(q, cells, span, head, &fate, &maxc, 1000000);
                    if (fate == 2) { capped++; continue; }
                    if (st > best || maxc > bestc) {
                        char buf[64]; int k = 0;
                        buf[k++] = 'A' + q; buf[k++] = ':';
                        for (int i = 0; i < span; i++) {
                            if (i == head) buf[k++] = '[';
                            buf[k++] = '0' + cells[i];
                            if (i == head) buf[k++] = ']';
                        }
                        buf[k] = 0;
                        if (st > best) { best = st; strcpy(bs, buf); }
                        if (maxc > bestc) { bestc = maxc; strcpy(bc, buf); }
                    }
                }
            }
        }
        printf("span %2d: slowest %ld %s   most crossings %ld %s   capped %ld\n", span, best, bs, bestc, bc, capped);
        fflush(stdout);
    }
    return 0;
}
