// Lazy search for two-symbol register readers of four states that run with
// the bare return walk L M (no F), so that the reader's exit can leave no
// double zero. Notes: ../../12x2-reader.md sections 1-2.
//
//   cc -O2 -o readers readers.c
//   ./readers <mode> [maxlen] [seconds] [rightonly] [fraction]
//
// fraction (default 1): accept a table when it gives this fraction of the
// 2^N words for some N; below 1 it lists the near misses.
//
// mode 0 (main): walk L0 = 0LM, L1 = 1LL, M1 = 1LL; the turn M0 is searched.
// mode 1 (control): the walk of the (13, 2) with F1 = 1LL (no repair):
//   M0 = 1LF, F1 = 1LL, and the turn F0 is searched. ais523's reader
//   (U V W X) must come out of this mode.
// mode 2: as mode 0, but the walk is L M N turning at 0 0 0 (N0 searched,
//   M0 = 0LN, N1 = 1LL): a second control, another way to pay for F.
//
// A probe is a register string r (first cell 1, length 1..maxlen) on
//     blank  r  0  1 1 1 ...          (delimiter at DELTA, gap after it)
// started in L on the gap's first cell. One cycle: L, M walk left, the turn
// starts the reader, the reader leaves by an exit:
//   PA: push, into A, moving right off the delimiter (lands on DELTA + 1);
//   PD: pop, into D, the same;
//   PB: push, into B, moving right onto the delimiter while it holds 0
//       (B0 = 0RI, I1 = 1RA put A on the gap: the route of sep12's Z0).
// The reader may not read right of the delimiter. Then L starts again on
// the gap. A probe succeeds if it runs K cycles; its commands from cycle
// T0 on are recorded when periodic with period N in {3, 4, 5}.
// A table is accepted when for some N all 2^N command words of period N
// (at cycle T0) come out of its succeeding probes.
//
// Lazy: an entry is chosen when a probe first reads it. Probes that fail
// are dropped (they are not registers of this reader); the branch is cut
// when the succeeded words plus the undetermined probes cannot reach 2^N
// for any N. Reader states are named in order of first use; the turn goes
// to state 0.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define TL 200
#define DELTA 160
#define K 22
#define T0 8
#define NR 4          // reader states 0..3
#define SL 4
#define SM 5
#define SF 6          // F in mode 1, N in mode 2
#define PA 7
#define PB 8
#define PD 9
#define NENT 9        // 8 reader entries + the turn
#define TURN 8
#define MAXP 4096

static int mode, maxlen = 10, rightonly = 0, need3 = 8, need4 = 16, need5 = 32;
static int table[NENT];           // -1 undefined; else w | dir<<1 | next<<2
static int nprobe;
static unsigned short probe[MAXP]; static unsigned char plen[MAXP];
static long long nodes, accepted, complete_tables;
static int best4, best3, best5;
static double deadline; static int timed_out;

static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }

enum { FAIL = 0, OK = 1, NEED = 2 };

// returns OK with seq filled, FAIL, or NEED with *need set
static int run(int p, int *need, unsigned char *seq) {
    unsigned char t[TL];
    memset(t, 0, sizeof t);
    int len = plen[p];
    for (int i = 0; i < len; i++) t[DELTA - len + i] = (probe[p] >> (len - 1 - i)) & 1;
    t[DELTA] = 0;
    for (int i = DELTA + 1; i < TL; i++) t[i] = 1;
    int lo = DELTA - len;               // leftmost cell that may be nonblank
    int head = DELTA + 1, st = SL;
    for (int c = 0; c < K; c++) {
        int budget = 12 * (DELTA - lo + 4) + 60, steps = 0;
        for (;;) {
            if (head < 4) return FAIL;
            if (st < NR && head > DELTA) return FAIL;
            int s = t[head], e;
            if (st == SL) e = s ? (1 | 0 << 1 | SL << 2) : (0 | 0 << 1 | SM << 2);
            else if (st == SM) {
                if (s) e = 1 | 0 << 1 | SL << 2;
                else if (mode == 1) e = 1 | 0 << 1 | SF << 2;          // M0 = 1LF
                else if (mode == 2) e = 0 | 0 << 1 | SF << 2;          // M0 = 0LN
                else { e = table[TURN]; if (e < 0) { *need = TURN; return NEED; } }
            } else if (st == SF) {
                if (s) e = 1 | 0 << 1 | SL << 2;                       // F1 / N1 = 1LL
                else { e = table[TURN]; if (e < 0) { *need = TURN; return NEED; } }
            } else {
                e = table[2 * st + s];
                if (e < 0) { *need = 2 * st + s; return NEED; }
            }
            int w = e & 1, dir = (e >> 1) & 1, nx = e >> 2;
            t[head] = w;
            if (w && head < lo) lo = head;
            head += dir ? 1 : -1;
            if (nx >= PA) {
                if (nx == PB) { if (head != DELTA || t[DELTA] != 0) return FAIL; }
                else if (head != DELTA + 1) return FAIL;
                seq[c] = (nx == PD);
                head = DELTA + 1; st = SL;
                break;
            }
            st = nx;
            if (++steps > budget) return FAIL;
        }
    }
    return OK;
}

static int periodic_word(const unsigned char *seq, int N) {
    for (int t = T0; t + N < K; t++) if (seq[t] != seq[t + N]) return -1;
    int w = 0;
    for (int i = 0; i < N; i++) w |= seq[T0 + i] << i;
    return w;
}

static const char *ST = "ABCD";
static void entry_str(int e, char *o) {
    if (e < 0) { strcpy(o, "???"); return; }
    int w = e & 1, dir = (e >> 1) & 1, nx = e >> 2;
    o[0] = '0' + w; o[1] = dir ? 'R' : 'L';
    o[2] = nx < NR ? ST[nx] : nx == SL ? 'L' : nx == SM ? 'M' : nx == SF ? 'F' : nx == PA ? 'a' : nx == PB ? 'b' : 'd';
    o[3] = 0;
}
static void print_table(FILE *f) {
    char o[8];
    for (int s = 0; s < NR; s++) {
        entry_str(table[2 * s], o); fprintf(f, "%s", o);
        entry_str(table[2 * s + 1], o); fprintf(f, "%s", o);
        fprintf(f, s < NR - 1 ? "_" : "");
    }
    entry_str(table[TURN], o);
    fprintf(f, "  turn %s", o);
}

static void search(int *und, int nund, int named, unsigned *S3, unsigned *S4, unsigned *S5) {
    nodes++;
    if ((nodes & 0xfff) == 0 && now() > deadline) { timed_out = 1; return; }
    if (timed_out) return;
    unsigned s3 = S3[0], s4[1] = {S4[0]};
    unsigned s5 = S5[0];
    (void)s4;
    unsigned char seq[K];
    int needcount[NENT] = {0};
    int *nu = malloc(sizeof(int) * (nund + 1)); int nn = 0;
    unsigned S3n = s3, S4n = S4[0], S5n = s5;
    for (int i = 0; i < nund; i++) {
        int need, r = run(und[i], &need, seq);
        if (r == NEED) { nu[nn++] = und[i]; needcount[need]++; }
        else if (r == OK) {
            int w;
            if ((w = periodic_word(seq, 3)) >= 0) S3n |= 1u << w;
            if ((w = periodic_word(seq, 4)) >= 0) S4n |= 1u << w;
            if ((w = periodic_word(seq, 5)) >= 0) S5n |= 1u << w;
        }
    }
    int c3 = __builtin_popcount(S3n), c4 = __builtin_popcount(S4n), c5 = __builtin_popcount(S5n);
    if (c3 + nn < need3 && c4 + nn < need4 && c5 + nn < need5) { free(nu); return; }
    if (nn == 0) {
        complete_tables++;
        if (c4 > best4) best4 = c4;
        if (c3 > best3) best3 = c3;
        if (c5 > best5) best5 = c5;
        if (c3 >= need3 || c4 >= need4 || c5 >= need5) {
            accepted++;
            printf("FOUND "); print_table(stdout);
            printf("   period3 %d/8 period4 %d/16 period5 %d/32\n", c3, c4, c5);
            fflush(stdout);
        }
        free(nu); return;
    }
    int bi = -1, bc = -1;
    for (int k = 0; k < NENT; k++) if (needcount[k] > bc) { bc = needcount[k]; bi = k; }
    // choices for entry bi
    for (int w = 0; w < 2; w++) for (int dir = 0; dir < 2; dir++) {
        int maxnx;
        if (bi == TURN) {
            int e = w | dir << 1 | 0 << 2;      // the turn starts state 0
            if (rightonly && !dir) continue;
            table[bi] = e;
            search(nu, nn, named < 1 ? 1 : named, &S3n, &S4n, &S5n);
            table[bi] = -1;
            continue;
        }
        maxnx = named < NR ? named : NR - 1;     // a new state is the lowest unnamed
        for (int nx = 0; nx <= SM + 3; nx++) {
            int code;
            if (nx <= maxnx) code = nx;
            else if (nx < NR) continue;
            else if (nx == NR) code = SL;
            else if (nx == NR + 1) code = SM;
            else if (nx == NR + 2) code = PA;
            else if (nx == NR + 3) code = PB;
            else if (nx == NR + 4) code = PD;
            else continue;
            if (code >= PA && !dir) continue;   // exits move right
            if (rightonly && !dir) continue;
            if (rightonly && (code == SL || code == SM)) continue;
            table[bi] = w | dir << 1 | code << 2;
            int nnamed = (code < NR && code + 1 > named) ? code + 1 : named;
            search(nu, nn, nnamed, &S3n, &S4n, &S5n);
            table[bi] = -1;
            if (timed_out) { free(nu); return; }
        }
    }
    free(nu);
}

int main(int argc, char **argv) {
    mode = argc > 1 ? atoi(argv[1]) : 0;
    maxlen = argc > 2 ? atoi(argv[2]) : 10;
    double secs = argc > 3 ? atof(argv[3]) : 300;
    rightonly = argc > 4 ? atoi(argv[4]) : 0;
    if (argc > 5) { double f = atof(argv[5]); need3 = (int)(f * 8 + 0.999); need4 = (int)(f * 16 + 0.999); need5 = (int)(f * 32 + 0.999); }
    for (int len = 1; len <= maxlen; len++)
        for (int v = 1 << (len - 1); v < (1 << len); v++) { probe[nprobe] = v; plen[nprobe] = len; nprobe++; }
    for (int k = 0; k < NENT; k++) table[k] = -1;
    int *und = malloc(sizeof(int) * nprobe);
    for (int i = 0; i < nprobe; i++) und[i] = i;
    unsigned z3 = 0, z4 = 0, z5 = 0;
    deadline = now() + secs;
    double t0 = now();
    // the turn is the first entry any probe reads; named = 0 until it is set
    search(und, nprobe, 0, &z3, &z4, &z5);
    printf("mode %d maxlen %d rightonly %d: %s, %lld nodes, %lld complete tables, %lld accepted, best period3 %d/8 period4 %d/16 period5 %d/32, %.1f s\n",
           mode, maxlen, rightonly, timed_out ? "TIMED OUT" : "complete", nodes, complete_tables, accepted, best3, best4, best5, now() - t0);
    return 0;
}
