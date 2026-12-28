// Lazy search for two-symbol tables that run the parity queue of the (13, 2),
// tested on whole cycles. Notes: ../../12x2.md.
//
//   cc -O2 -o /tmp/cyclesearch cyclesearch.c
//   /tmp/cyclesearch <names> <rows> <seconds> [variant [slack]]
//
// <names>: one letter per state, in row order; the first five are the reader
//          U V W X and the return state L. <rows>: the rows as in the
//          repository's standard format, "??????" or "???" for free entries.
// variant: 0 the parity queue (default); 2 tokens 1 / 01 in place of
//          101 / 0101; 3 the parity queue without the halting tests (a pop
//          of the empty queue may do anything).
// slack:   each test's step budget is the number of steps the (13, 2) takes
//          on it plus this many (default 12); -1 for a loose budget.
//
// A test is one cycle. It starts in L on the blank left of the register,
//     pairs 1b   0   1^g   0   queue
// and ends the next time L stands on the blank left of everything written.
// The tape there is decoded with the same layout and compared with the
// system: the register must be its inclusive prefix XOR, with at most one
// neutral pair added on the left; the gap any length >= 2; the queue exact.
// The command is the XOR of the register (1 = pop). A pop of the empty queue
// has to halt before the next turn.
//
// An entry is chosen only when a test first reads it: every write, move and
// state, and the halt once. A state no entry names yet may only be the lowest
// such.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define TAPE 112
#define ORG 24
#define MAXT 20000
#define MAXS 16

typedef struct { unsigned char t[TAPE]; int pos, state, steps, lo, phase; } Cfg;
typedef struct {
    Cfg init; int budget, halt, push, lo0, delim, mark, end;
    int nv; unsigned char v[16];
    int nq; unsigned char q[32];
} Test;

static Test tests[MAXT]; static int ntests;
static int S;                      // states
static int table[2 * MAXS];        // -1 unknown, -2 halt, else w | dir<<1 | next<<2
static int top;                    // unused
static int named[MAXS];            // states some entry names, or with a fixed row
static int halts;                  // halt assigned?
static long long nodes, found, bydepth[64], bytest[MAXT]; static int depth, maxti;
static double deadline; static int timed_out;
static char names[MAXS + 1];
static int variant;
static int Lst = 4;
static int slack = 12;
// the (13, 2) in the order U V W X L M A D B I F J P, for the budgets
static const char *REF_NAMES = "UVWXLMADBIFJP";
static const char *REF_ROWS = "0RA1RV_0RU1RW_0RD1RX_1RW0RU_0LM1LL_1LF1LL_0RB1RA_1RJ1RD_0RI1RB_1RM1RA_0RU0LD_0RP0LL_---1LL";

static double now(void) { struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts); return ts.tv_sec + ts.tv_nsec * 1e-9; }

static void show(void) {
    for (int s = 0; s < S; s++) {
        for (int b = 0; b < 2; b++) {
            int a = table[2 * s + b];
            if (a == -1) printf("???");
            else if (a == -2) printf("---");
            else printf("%d%c%c", a & 1, (a >> 1) & 1 ? 'R' : 'L', names[a >> 2]);
        }
        printf(s + 1 < S ? "_" : "\n");
    }
    fflush(stdout);
}

static int lowest_one(const Cfg *c, int from) {
    for (int i = from; i < TAPE; i++) if (c->t[i]) return i;
    return TAPE;
}

// Decode at a turn and compare with the test's expectation.
static int check(const Test *T, const Cfg *c) {
    int i = c->lo, nv = 0; unsigned char v[40];
    while (i + 1 < TAPE && c->t[i] == 1) { if (nv >= 40) return 0; v[nv++] = c->t[i + 1]; i += 2; }
    if (i >= TAPE || c->t[i] != 0) return 0;
    i++;
    int g = 0; while (i < TAPE && c->t[i] == 1) { g++; i++; }
    if (g < 2 || i >= TAPE) return 0;
    i++;                                       // the marker
    int hi = TAPE - 1; while (hi >= i && c->t[hi] == 0) hi--;
    int nq = hi - i + 1;
    if (nq != T->nq) return 0;
    for (int k = 0; k < nq; k++) if (c->t[i + k] != T->q[k]) return 0;
    int extra = nv - T->nv;
    if (extra < 0 || extra > 1) return 0;
    for (int k = 0; k < extra; k++) if (v[k]) return 0;
    for (int k = 0; k < T->nv; k++) if (v[extra + k] != T->v[k]) return 0;
    return 1;
}

// Phase 0, the turn: the first reader state must start on the register as it
// was, with at most a neutral pair 1 0 written just left of it.
static int turn_ok(const Test *T, const Cfg *c) {
    int lo0 = T->lo0;
    for (int i = lo0; i < TAPE; i++) if (c->t[i] != T->init.t[i]) return 0;
    int pair = c->t[lo0 - 2] == 1 && c->t[lo0 - 1] == 0;
    for (int i = 0; i < lo0 - 2; i++) if (c->t[i]) return 0;
    if (!pair && (c->t[lo0 - 2] || c->t[lo0 - 1])) return 0;
    if (c->state == 0 && c->pos == lo0) return 1;
    if (pair && c->state == 0 && c->pos == lo0 - 2) return 1;
    if (pair && c->state == 1 && c->pos == lo0 - 1) return 1;
    return 0;
}

// Phase 2: L inside the old data or gap, walking back. From there on L and M
// cross to the delimiter without turning, so everything right of the head
// is final: ones, a marker, the queue, blanks.
static int right_ok(const Test *T, const Cfg *c) {
    int hi = TAPE - 1; while (hi > c->pos && c->t[hi] == 0) hi--;
    if (T->push) {                             // the marker stays where it was
        int q0 = T->mark + 1;
        if (hi - q0 + 1 != T->nq && !(T->nq == 0 && hi <= c->pos)) return 0;
        int i = c->pos + 1;
        for (; i < T->mark; i++) if (c->t[i] != 1) return 0;
        if (i == T->mark && c->t[i] != 0) return 0;
        if (i == T->mark) i++;
        for (; i <= hi; i++) if (c->t[i] != T->q[i - q0]) return 0;
        return 1;
    }
    int i = c->pos + 1;
    while (i < TAPE && c->t[i] == 1) i++;
    if (i >= TAPE || c->t[i] != 0) return 0;
    i++;
    if (hi - i + 1 != T->nq && !(T->nq == 0 && hi < i)) return 0;
    for (int k = 0; k < T->nq; k++) if (c->t[i + k] != T->q[k]) return 0;
    return 1;
}

static void visit(int ti, Cfg c) {
    nodes++; bydepth[depth]++; bytest[ti]++; if (ti > maxti) maxti = ti;
    if ((nodes & 0xfffff) == 0 && now() > deadline) timed_out = 1;
    if (timed_out) return;
    for (;;) {
        const Test *T = &tests[ti];
        for (;;) {
            if (c.steps > 0 && c.state == Lst && c.pos == c.lo - 1 && c.t[c.pos] == 0) {
                if (T->halt || !check(T, &c)) { if (getenv("DBG")) fprintf(stderr, "check fails test %d\n", ti); return; }
                break;
            }
            if (c.pos < c.lo - 4 || c.pos > T->end + 8) return;
            if (c.phase == 0) {
                if (c.pos > T->lo0 || c.pos < T->lo0 - 5 || c.steps > 6) return;
                if (c.state < 4) { if (!turn_ok(T, &c)) { if (getenv("DBG")) fprintf(stderr, "turn fails test %d at step %d state %d pos %d\n", ti, c.steps, c.state, c.pos - T->lo0); return; } c.phase = 1; }
                else if (c.steps > 14) { if (getenv("DBG")) fprintf(stderr, "slow turn %d\n", ti); return; }
            } else if (c.phase == 1) {
                if (c.state >= 4) c.phase = 2;
            } else if (c.phase == 2 && !T->halt && c.state == Lst) {
                int lim = T->push ? T->end - 2 : T->mark - 1;
                if (c.pos <= lim && c.pos > T->delim) { if (!right_ok(T, &c)) { if (getenv("DBG")) fprintf(stderr, "right fails test %d pos %d\n", ti, c.pos - T->lo0); return; } c.phase = 3; }
            }
            int key = 2 * c.state + c.t[c.pos];
            int a = table[key];
            if (a == -1) {
                int fresh = -1;
                for (int k = 0; k < S; k++) if (!named[k]) { fresh = k; break; }
                for (int nx = 0; nx < S; nx++) {
                    if (!named[nx] && nx != fresh) continue;
                    for (int d = 0; d < 2; d++)
                        for (int w = 0; w < 2; w++) {
                            int was = named[nx];
                            named[nx] = 1;
                            table[key] = w | d << 1 | nx << 2;
                            depth++; visit(ti, c); depth--;
                            table[key] = -1; named[nx] = was;
                        }
                }
                if (!halts && T->halt) {
                    halts = 1; table[key] = -2;
                    depth++; visit(ti, c); depth--;
                    table[key] = -1; halts = 0;
                }
                return;
            }
            if (a == -2) { if (!T->halt) return; break; }
            {   // the head still has to reach the place of the work, then the left end
                int left = T->budget - c.steps, need;
                int home = c.lo - 1;
                if (c.phase <= 2 && !T->halt) {
                    int site = T->push ? T->end + 2 : T->mark;
                    need = abs(c.pos - site) + (site - home);
                } else need = T->halt ? 0 : c.pos - home;
                if (need > left) return;
            }
            if (c.steps >= T->budget) { if (getenv("DBG")) fprintf(stderr, "budget test %d\n", ti); return; }
            int w = a & 1;
            if (w && c.pos < c.lo) c.lo = c.pos;
            c.t[c.pos] = w;
            if (!w && c.pos == c.lo) c.lo = lowest_one(&c, c.pos);
            c.pos += (a >> 1) & 1 ? 1 : -1;
            c.state = a >> 2;
            c.steps++;
            if (c.pos < 1 || c.pos >= TAPE - 1) return;
        }
        if (++ti == ntests) break;
        c = tests[ti].init;
    }
    found++;
    show();
}

// ---- tests ----

static int nqueues; static unsigned char queues[200][16]; static int qlen[200];

static void gen_queues(int maxlen) {
    // valid queues: words 1 and 01, so no 00 and ending in 1; and the empty one
    nqueues = 0;
    for (int n = 0; n <= maxlen; n++)
        for (int m = 0; m < (1 << n); m++) {
            unsigned char q[16]; int ok = 1;
            for (int k = 0; k < n; k++) q[k] = (m >> k) & 1;
            if (n && q[n - 1] != 1) ok = 0;
            for (int k = 0; k + 1 < n; k++) if (!q[k] && !q[k + 1]) ok = 0;
            if (!ok) continue;
            memcpy(queues[nqueues], q, n); qlen[nqueues] = n; nqueues++;
        }
}

static void add_test(const unsigned char *u, int n, int g, const unsigned char *q, int nq) {
    Test *T = &tests[ntests++];
    memset(&T->init, 0, sizeof T->init);
    int p = ORG;
    for (int k = 0; k < n; k++) { T->init.t[p++] = 1; T->init.t[p++] = u[k]; }
    T->init.t[p++] = 0;
    for (int k = 0; k < g; k++) T->init.t[p++] = 1;
    T->init.t[p++] = 0;
    for (int k = 0; k < nq; k++) T->init.t[p++] = q[k];
    T->init.pos = ORG - 1; T->init.state = Lst; T->init.steps = 0; T->init.lo = ORG; T->init.phase = 0;
    T->lo0 = ORG; T->delim = ORG + 2 * n; T->mark = ORG + 2 * n + 1 + g; T->end = T->mark + 1 + nq;
    int x = 0;
    for (int k = 0; k < n; k++) { x ^= u[k]; T->v[k] = x; }
    T->nv = n;
    int len = 2 * n + g + nq + 2;
    T->budget = 3 * len + 40;
    T->halt = 0; T->push = !x;
    if (x) {                                   // pop
        if (nq == 0) { T->halt = 1; T->nq = 0; }
        else { T->nq = nq - 1; memcpy(T->q, q + 1, nq - 1); }
    } else {                                   // push
        int z = 0; for (int k = 0; k < nq; k++) z ^= !q[k];
        memcpy(T->q, q, nq); T->nq = nq;
        if (variant == 2) {
            if (!z) T->q[T->nq++] = 1;
            else { T->q[T->nq++] = 0; T->q[T->nq++] = 1; }
        } else if (!z) { T->q[T->nq++] = 1; T->q[T->nq++] = 0; T->q[T->nq++] = 1; }
        else { T->q[T->nq++] = 0; T->q[T->nq++] = 1; T->q[T->nq++] = 0; T->q[T->nq++] = 1; }
    }
}

static void gen_tests(void) {
    gen_queues(7);
    // registers: pops end in prefix XOR 1; pushes end in 1 0 (the pop before)
    static const char *pops[] = {"1", "01", "10", "0001", "0111", "1101", "1011", "0100"};
    static const char *pushes[] = {"11", "011", "101", "0011", "1111", "0101", "1001"};
    unsigned char u[16];
    // early, sharp tests first
    int order[] = {1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12};
    (void)order;
    for (int pass = 0; pass < 3; pass++) {
        int qmax = pass == 0 ? 3 : pass == 1 ? 5 : 7;
        int qmin = pass == 0 ? 0 : pass == 1 ? 4 : 6;
        for (int r = 0; r < 8; r++) {
            int g = 2 + (r % 3);
            const char *pp = pops[r], *ps = pushes[r % 7];
            for (int qi = 0; qi < nqueues; qi++) {
                if (qlen[qi] < qmin || qlen[qi] > qmax) continue;
                int n = strlen(pp); for (int k = 0; k < n; k++) u[k] = pp[k] - '0';
                add_test(u, n, g, queues[qi], qlen[qi]);
                n = strlen(ps); for (int k = 0; k < n; k++) u[k] = ps[k] - '0';
                add_test(u, n, g, queues[qi], qlen[qi]);
            }
        }
    }
}

static int parse(const char *nm, const char *rows, int *tab, int *topp) {
    int s = 0, b = 0, tp = -1;
    for (const char *p = rows; *p; ) {
        if (*p == '_') { p++; continue; }
        if (p[0] == '?') { tab[2 * s + b] = -1; p += 3; }
        else if (p[0] == '-') { tab[2 * s + b] = -2; p += 3; }
        else {
            int nx = strchr(nm, p[2]) - nm;
            tab[2 * s + b] = (p[0] - '0') | (p[1] == 'R') << 1 | nx << 2;
            if (nx > tp) tp = nx;
            p += 3;
        }
        if (++b == 2) { b = 0; s++; }
    }
    if (topp) *topp = tp;
    return s;
}

// steps the reference takes on a test, or -1
static int ref_steps(const int *tab, const Test *T) {
    Cfg c = T->init;
    for (;;) {
        if (c.steps > 0 && c.state == Lst && c.pos == c.lo - 1 && c.t[c.pos] == 0)
            return check(T, &c) && !T->halt ? c.steps : -1;
        int a = tab[2 * c.state + c.t[c.pos]];
        if (a == -2) return T->halt ? c.steps : -1;
        if (c.steps > 10000) return -1;
        int w = a & 1;
        if (w && c.pos < c.lo) c.lo = c.pos;
        c.t[c.pos] = w;
        if (!w && c.pos == c.lo) c.lo = lowest_one(&c, c.pos);
        c.pos += (a >> 1) & 1 ? 1 : -1;
        c.state = a >> 2;
        c.steps++;
    }
}

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: %s names rows seconds [variant]\n", argv[0]); return 2; }
    strncpy(names, argv[1], MAXS); S = strlen(names);
    variant = argc > 4 ? atoi(argv[4]) : 0;
    slack = argc > 5 ? atoi(argv[5]) : 12;
    int s = parse(names, argv[2], table, &top);
    for (int k = 0; k < 2 * s; k++) if (table[k] >= 0) { named[table[k] >> 2] = 1; named[k / 2] = 1; }
    for (int k = 0; k < 2 * S; k++) if (table[k] == -2) halts = 1;
    if (s != S) { fprintf(stderr, "rows %d != states %d\n", s, S); return 2; }
    gen_tests();
    // pops of a nonempty queue first, then pushes, halting tests last
    { static Test tmp[MAXT]; int m = 0;
      for (int k = 0; k < ntests; k++) if (!tests[k].halt && !tests[k].push) tmp[m++] = tests[k];
      for (int k = 0; k < ntests; k++) if (tests[k].push) tmp[m++] = tests[k];
      if (variant != 3) for (int k = 0; k < ntests; k++) if (tests[k].halt) tmp[m++] = tests[k];
      ntests = m;
      memcpy(tests, tmp, sizeof(Test) * ntests); }
    if (slack >= 0 && (variant == 0 || variant == 3)) {
        int rt[2 * MAXS]; parse(REF_NAMES, REF_ROWS, rt, NULL);
        for (int k = 0; k < ntests; k++) {
            int st = ref_steps(rt, &tests[k]);
            if (st < 0) { fprintf(stderr, "reference fails test %d\n", k); return 2; }
            tests[k].budget = st + slack;
        }
    }
    fprintf(stderr, "%d states, %d tests, top named %d\n", S, ntests, top);
    deadline = now() + atof(argv[3]);
    double t0 = now();
    visit(0, tests[0].init);
    fprintf(stderr, "%s: %lld nodes, %lld tables, %.1f s\n",
            timed_out ? "stopped at the time limit" : "complete", nodes, found, now() - t0);
    if (getenv("STATS")) {
        for (int k = 0; k < 20; k++) if (bydepth[k]) fprintf(stderr, "  depth %d: %lld\n", k, bydepth[k]);
        fprintf(stderr, "  furthest test %d\n", maxti);
        for (int k = 0; k <= maxti && k < 40; k++) fprintf(stderr, "  test %d: %lld\n", k, bytest[k]);
    }
    return 0;
}
