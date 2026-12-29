// Lazy search for two-symbol register readers of four states that run with
// the bare return walk L M (no F), so that the reader's exit can leave no
// double zero. Notes: ../../12x2-reader.md sections 1-2.
//
//   cc -O2 -o readers readers.c
//   ./readers eval <mode> <rows> <turn>       (score one table; see eval_main)
//   ./readers <mode> [maxlen] [seconds] [rightonly] [fraction] [only4] [budget] [maxleft] [plain] [turnw] [flipped] [splitm splitj]
//
// mode 0 (main): walk L0 = 0LM, L1 = 1LL, M1 = 1LL; the turn M0 is searched.
// mode 1 (control): the walk of the (13, 2) with F1 = 1LL (no repair):
//   M0 = 1LF, F1 = 1LL, and the turn F0 is searched. ais523's reader
//   (U V W X) must come out of this mode.
// mode 2: as mode 0, but the walk is L M N turning at 0 0 0 (N0 searched,
//   M0 = 0LN, N1 = 1LL): a second control, another way to pay for F.
// maxlen (10): probes are all strings of length 1..maxlen with a leading 1.
// rightonly (0): 1 = every reader entry and the turn move right.
// fraction (1): accept a table when it gives this fraction of the 2^N words
//   for some N; below 1 it lists the near misses.
// only4 (0): judge by period 4 alone (prunes harder).
// budget (12): a cycle may take budget * (register extent + 4) + 60 steps.
// maxleft (8): at most this many of the eight reader entries move left.
// plain (0): 1 = the turn moves right and no reader entry goes into L or M.
// turnw (-1): 0 or 1 fixes the turn's written symbol (to split a run).
// flipped (0): 1 = also the exits that reach the gap with the push walk's
//   parity flipped: into A onto the delimiter, into B off it (a different
//   queue system, since the push writes the other token).
// splitm splitj (1 0): explore only the branches j, j + m, j + 2m, ... of
//   the entry chosen after the turn, so m runs cover the tree between them
//   (with turnw fixed, branchno counts the branches of that one node).
//
// A probe is a register string r on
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
// to state 0. A probe that blocks on an undefined entry is kept as it
// stands and resumed in the children.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define TL 200
#define DELTA 160
#define K 22
#define T0 8
#ifndef NR
#define NR 4          // reader states 0..NR-1 (cc -DNR=5 for the eval of a five-state control)
#endif
#define SL (NR)
#define SM (NR + 1)
#define SF (NR + 2)   // F in mode 1, N in mode 2
#define PA (NR + 3)
#define PB (NR + 4)
#define PD (NR + 5)
#define PA2 (NR + 6)  // push into A onto the delimiter (A0 counts it: the walk's parity flips)
#define PB2 (NR + 7)  // push into B off the delimiter (the same parity as PA2)
#define NENT (2 * NR + 1)   // the reader's entries + the turn
#define TURN (2 * NR)
#define MAXP 4096

typedef struct {
    unsigned char t[TL];
    short head, st, c, lo;
    int steps;
    unsigned char seq[K];
} Pr;

static int mode, maxlen = 10, rightonly = 0, need3 = 8, need4 = 16, need5 = 32;
static int only4 = 0, budget_mul = 12, maxleft = 8, nleft = 0, plain = 0, turnw = -1, flipped = 0;
static int splitm = 1, splitj = 0, branchno;   // at depth 1, only branches j mod m
static int table[NENT];           // -1 undefined; else w | dir<<1 | next<<2
static long long nodes, accepted, complete_tables;
static int best4, best3, best5;
static double deadline; static int timed_out;
static int depth, pathi[16], pathe[16];

static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }

enum { FAIL = 0, OK = 1, NEED = 2 };

// loop detection within a cycle: (cell, state) seen again with no cell
// changed since is a loop
static unsigned vis_id[TL][NR + 3], vis_w[TL][NR + 3], sweep_id;

static int run(Pr *p, int *need) {
    unsigned char *t = p->t;
    int head = p->head, st = p->st, lo = p->lo, steps = p->steps;
    unsigned writes = 0; sweep_id++;
    for (; p->c < K; p->c++) {
        int budget = budget_mul * (DELTA - lo + 4) + 60;
        for (;;) {
            if (head < 4) return FAIL;
            if (st < NR && head > DELTA) return FAIL;
            int s = t[head], e;
            if (st == SL) e = s ? (1 | 0 << 1 | SL << 2) : (0 | 0 << 1 | SM << 2);
            else if (st == SM) {
                if (s) e = 1 | 0 << 1 | SL << 2;
                else if (mode == 1) e = 1 | 0 << 1 | SF << 2;          // M0 = 1LF
                else if (mode == 2) e = 0 | 0 << 1 | SF << 2;          // M0 = 0LN
                else e = table[TURN];
                if (e < 0) { *need = TURN; goto block; }
            } else if (st == SF) {
                if (s) e = 1 | 0 << 1 | SL << 2;                       // F1 / N1 = 1LL
                else e = table[TURN];
                if (e < 0) { *need = TURN; goto block; }
            } else {
                e = table[2 * st + s];
                if (e < 0) { *need = 2 * st + s; goto block; }
            }
            if (vis_id[head][st] == sweep_id && vis_w[head][st] == writes) return FAIL;
            vis_id[head][st] = sweep_id; vis_w[head][st] = writes;
            int w = e & 1, dir = (e >> 1) & 1, nx = e >> 2;
            if (t[head] != w) writes++;
            t[head] = w;
            if (w && head < lo) lo = head;
            head += dir ? 1 : -1;
            if (nx >= PA) {
                if (nx == PB || nx == PA2) { if (head != DELTA || t[DELTA] != 0) return FAIL; }
                else if (head != DELTA + 1) return FAIL;
                p->seq[p->c] = (nx == PD);
                head = DELTA + 1; st = SL; steps = 0; writes = 0; sweep_id++;
                break;
            }
            st = nx;
            if (++steps > budget) return FAIL;
        }
    }
    return OK;
block:
    p->head = head; p->st = st; p->lo = lo; p->steps = steps;
    return NEED;
}

static int periodic_word(const unsigned char *seq, int N) {
    for (int t = T0; t + N < K; t++) if (seq[t] != seq[t + N]) return -1;
    int w = 0;
    for (int i = 0; i < N; i++) w |= seq[T0 + i] << i;
    return w;
}

static const char *ST = "ABCDEFGH";
static void entry_str(int e, char *o) {
    if (e < 0) { strcpy(o, "???"); return; }
    int w = e & 1, dir = (e >> 1) & 1, nx = e >> 2;
    o[0] = '0' + w; o[1] = dir ? 'R' : 'L';
    o[2] = nx < NR ? ST[nx] : nx == SL ? 'L' : nx == SM ? 'M' : nx == SF ? 'F' : nx == PA ? 'a' : nx == PB ? 'b' : nx == PD ? 'd' : nx == PA2 ? 'A' : 'B';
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

static void search(Pr *und, int nund, int named, unsigned S3, unsigned S4, unsigned S5) {
    nodes++;
    if ((nodes & 0xfff) == 0 && now() > deadline) timed_out = 1;
    if (timed_out) return;
    int needcount[NENT] = {0};
    int nn = 0;
    // run every undetermined probe on; the blocked ones are compacted to the front
    for (int i = 0; i < nund; i++) {
        int need, r = run(&und[i], &need);
        if (r == NEED) { if (nn != i) und[nn] = und[i]; nn++; needcount[need]++; }
        else if (r == OK) {
            int w;
            if ((w = periodic_word(und[i].seq, 3)) >= 0) S3 |= 1u << w;
            if ((w = periodic_word(und[i].seq, 4)) >= 0) S4 |= 1u << w;
            if ((w = periodic_word(und[i].seq, 5)) >= 0) S5 |= 1u << w;
        }
    }
    int c3 = __builtin_popcount(S3), c4 = __builtin_popcount(S4), c5 = __builtin_popcount(S5);
    if ((only4 || (c3 + nn < need3 && c5 + nn < need5)) && c4 + nn < need4) return;
    if (nn == 0) {
        complete_tables++;
        if (c4 > best4) best4 = c4;
        if (c3 > best3) best3 = c3;
        if (c5 > best5) best5 = c5;
        if (c4 >= need4 || (!only4 && (c3 >= need3 || c5 >= need5))) {
            accepted++;
            printf("FOUND "); print_table(stdout);
            printf("   period3 %d/8 period4 %d/16 period5 %d/32\n", c3, c4, c5);
            fflush(stdout);
        }
        return;
    }
    int bi = -1, bc = -1;
    for (int k = 0; k < NENT; k++) if (needcount[k] > bc) { bc = needcount[k]; bi = k; }
    int myd = depth++;
    if (myd < 16) { pathi[myd] = 0; pathe[myd] = bi; }
    Pr *child = malloc(sizeof(Pr) * nn);
    for (int w = 0; w < 2; w++) for (int dir = 0; dir < 2; dir++) {
        if (bi == TURN) {
            if ((rightonly || plain) && !dir) continue;
            if (turnw >= 0 && w != turnw) continue;
            table[bi] = w | dir << 1 | 0 << 2;      // the turn starts state 0
            memcpy(child, und, sizeof(Pr) * nn);
            search(child, nn, named < 1 ? 1 : named, S3, S4, S5);
            table[bi] = -1;
            if (timed_out) goto out;
            if (myd < 16) pathi[myd]++;
            continue;
        }
        int maxnx = named < NR ? named : NR - 1;     // a new state is the lowest unnamed
        for (int nx = 0; nx <= NR + 6; nx++) {
            int code;
            if (nx < NR) { if (nx > maxnx) continue; code = nx; }
            else if (nx == NR) code = SL;
            else if (nx == NR + 1) code = SM;
            else if (nx == NR + 2) code = PA;
            else if (nx == NR + 3) code = PB;
            else if (nx == NR + 4) code = PD;
            else if (!flipped) continue;
            else code = nx == NR + 5 ? PA2 : PB2;
            if (code >= PA && !dir) continue;   // exits move right
            if (rightonly && !dir) continue;
            if ((rightonly || plain) && (code == SL || code == SM)) continue;
            if (!dir && nleft >= maxleft) continue;
            if (myd == 1 && (branchno++ % splitm) != splitj) continue;
            table[bi] = w | dir << 1 | code << 2;
            nleft += !dir;
            int nnamed = (code < NR && code + 1 > named) ? code + 1 : named;
            memcpy(child, und, sizeof(Pr) * nn);
            search(child, nn, nnamed, S3, S4, S5);
            table[bi] = -1;
            nleft -= !dir;
            if (timed_out) goto out;
            if (myd < 16) pathi[myd]++;
        }
    }
out:
    free(child);
    depth--;
}

// "eval <mode> <rows> <turn>": score one table, rows as "e0e1_e0e1_..." with
// states A, B, ... and exits a (push off), b (push onto), d (pop off), L, M.
static int parse_entry(const char *e) {
    int w = e[0] - '0', dir = e[1] == 'R', nx;
    char c = e[2];
    if (c >= 'A' && c < 'A' + NR) nx = c - 'A';
    else if (c == 'L') nx = SL; else if (c == 'M') nx = SM;
    else if (c == 'a') nx = PA; else if (c == 'b') nx = PB; else if (c == 'd') nx = PD;
    else { fprintf(stderr, "bad entry %s\n", e); exit(1); }
    return w | dir << 1 | nx << 2;
}
static Pr *make_probes(int *np);
static int eval_main(int argc, char **argv) {
    mode = atoi(argv[2]);
    const char *rows = argv[3];
    for (int st = 0; st < NR; st++)
        for (int b = 0; b < 2; b++) table[2 * st + b] = parse_entry(rows + 7 * st + 3 * b);
    table[TURN] = parse_entry(argv[4]);
    // the turn goes to the state it names (the search always uses A)
    int np; Pr *pr = make_probes(&np);
    unsigned S3 = 0, S4 = 0, S5 = 0; int ok = 0;
    for (int i = 0; i < np; i++) {
        int need, r = run(&pr[i], &need);
        if (r == NEED) { fprintf(stderr, "undefined entry %d\n", need); exit(1); }
        if (r != OK) continue;
        ok++;
        int w;
        if ((w = periodic_word(pr[i].seq, 3)) >= 0) S3 |= 1u << w;
        if ((w = periodic_word(pr[i].seq, 4)) >= 0) S4 |= 1u << w;
        if ((w = periodic_word(pr[i].seq, 5)) >= 0) S5 |= 1u << w;
    }
    printf("eval mode %d %s turn %s: %d registers run %d cycles; period 3 %d/8, period 4 %d/16, period 5 %d/32\n",
           mode, rows, argv[4], ok, K, __builtin_popcount(S3), __builtin_popcount(S4), __builtin_popcount(S5));
    return 0;
}

static Pr *make_probes(int *npp) {
    int np = 0;
    Pr *und = malloc(sizeof(Pr) * MAXP);
    for (int len = 1; len <= maxlen; len++)
        for (int v = 1 << (len - 1); v < (1 << len); v++) {
            Pr *p = &und[np++];
            memset(p, 0, sizeof *p);
            for (int i = 0; i < len; i++) p->t[DELTA - len + i] = (v >> (len - 1 - i)) & 1;
            for (int i = DELTA + 1; i < TL; i++) p->t[i] = 1;
            p->head = DELTA + 1; p->st = SL; p->c = 0; p->lo = DELTA - len; p->steps = 0;
        }
    *npp = np;
    return und;
}

int main(int argc, char **argv) {
    if (argc > 4 && !strcmp(argv[1], "eval")) return eval_main(argc, argv);
    mode = argc > 1 ? atoi(argv[1]) : 0;
    maxlen = argc > 2 ? atoi(argv[2]) : 10;
    double secs = argc > 3 ? atof(argv[3]) : 300;
    rightonly = argc > 4 ? atoi(argv[4]) : 0;
    if (argc > 5) { double f = atof(argv[5]); need3 = (int)(f * 8 + 0.999); need4 = (int)(f * 16 + 0.999); need5 = (int)(f * 32 + 0.999); }
    only4 = argc > 6 ? atoi(argv[6]) : 0;
    budget_mul = argc > 7 ? atoi(argv[7]) : 12;
    maxleft = argc > 8 ? atoi(argv[8]) : 8;
    plain = argc > 9 ? atoi(argv[9]) : 0;
    turnw = argc > 10 ? atoi(argv[10]) : -1;
    flipped = argc > 11 ? atoi(argv[11]) : 0;
    splitm = argc > 12 ? atoi(argv[12]) : 1;
    splitj = argc > 13 ? atoi(argv[13]) : 0;
    int np;
    Pr *und = make_probes(&np);
    for (int k = 0; k < NENT; k++) table[k] = -1;
    deadline = now() + secs;
    double t0 = now();
    search(und, np, 0, 0, 0, 0);
    if (timed_out) {
        printf("stopped inside: ");
        for (int d = 0; d < 6; d++) printf("[entry %d, branch %d] ", pathe[d], pathi[d]);
        printf("\n");
    }
    printf("maxleft %d budget %d only4 %d plain %d turnw %d flipped %d split %d/%d; ", maxleft, budget_mul, only4, plain, turnw, flipped, splitj, splitm);
    printf("mode %d maxlen %d rightonly %d: %s, %lld nodes, %lld complete tables, %lld accepted, best period3 %d/8 period4 %d/16 period5 %d/32, %.1f s\n",
           mode, maxlen, rightonly, timed_out ? "TIMED OUT" : "complete", nodes, complete_tables, accepted, best3, best4, best5, now() - t0);
    return 0;
}
