// Lazy search over (5, 4) tables on layout M for the parity queue.
// Notes: ../../5x4-parity.md section 3. Tests: searchm_tests.py.
//
//   cc -O2 -o searchm searchm.c
//   python3 searchm_tests.py > tests.txt
//   ./searchm tests.txt <seconds> <most tables to print>
//
// Columns _ 0 1 x = 0 1 2 3. States: A = 0 (carry 0), B = 1 (carry 1), R = 2
// (the turn state), 3 and 4 free. Fixed: the sweep A0 A1 B0 B1 and the turn
// R_ = _ L A. Everything else is chosen when a test first reads it: 4 * 2 * 5
// actions, and the halt once. A state not yet named may only be the lowest.
//
// Layout before and after each command:
//   blanks, q[n-1] .. q[0] (bits), x^j (j >= 1), the register, blank END.
// A command starts on the rightmost x in A (push) or B (pop) and ends when
// the head is on END in R. The register must be unchanged then.
//
// File: lines "T n q0 q1 ... k c1 h1 c2 h2 ..." where the queue is given front
// first, c is 0 (push) or 1 (pop) and h = 1 means that command must halt; after
// each command that does not halt the expected queue follows: "E m b0 b1 ...".
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#define MAXT 8192
#define MAXOPS 8
#define TAPE 96
#define END 90
#define NREG 3
#define SEP (END - NREG - 1)
#ifndef S
#define S 5
#endif
#define K 4
typedef struct { int cmd, halt, n; unsigned char want[48]; } Op;
typedef struct { int len; unsigned char q[48]; int nops; Op ops[MAXOPS]; } Test;
static Test tests[MAXT]; static int ntests;
static short table[S * K];   // -1 unknown, -2 halt, else w*100 + d*50 + next (d 1 = right)
static const unsigned char REG[NREG] = {1, 2, 2};
static long long nodes, found; static int limit, timeup; static double deadline;

static int run(const Test *t, int *need) {          // 0 fail, 1 ok, 2 need
    unsigned char tape[TAPE]; memset(tape, 0, TAPE);
    for (int i = 0; i < t->len; i++) tape[SEP - 1 - i] = t->q[i];
    tape[SEP] = 3;
    for (int i = 0; i < NREG; i++) tape[SEP + 1 + i] = REG[i];
    for (int o = 0; o < t->nops; o++) {
        const Op *op = &t->ops[o];
        int head = SEP, state = op->cmd ? 1 : 0, steps = 0;
        int budget = 12 * (t->len + 4 * (o + 1)) + 60;
        while (!(head == END && state == 2)) {
            int key = state * K + tape[head], a = table[key];
            if (a == -1) { *need = key; return 2; }
            if (a == -2) { if (op->halt) return 1; return 0; }
            tape[head] = a / 100; head += (a / 50) % 2 ? 1 : -1; state = a % 50;
            if (++steps > budget || head <= 0 || head > END) return 0;
        }
        if (op->halt) return 0;
        for (int i = 0; i < NREG; i++) if (tape[SEP + 1 + i] != REG[i]) return 0;
        int j = SEP;
        if (tape[j] != 3) return 0;
        while (j > 0 && tape[j] == 3) j--;
        for (int i = 0; i < op->n; i++, j--) if (tape[j] != op->want[i]) return 0;
        for (; j >= 0; j--) if (tape[j]) return 0;
        // the next command starts on the rightmost x again: shift nothing
    }
    return 1;
}

static void show(void) {
    for (int s = 0; s < S; s++) {
        for (int k = 0; k < K; k++) {
            int a = table[s * K + k];
            if (a == -1) printf("???"); else if (a == -2) printf("---");
            else printf("%d%c%c", a / 100, (a / 50) % 2 ? 'R' : 'L', 'A' + a % 50);
        }
        if (s < S - 1) printf("_");
    }
    printf("\n"); fflush(stdout);
}

#define NK 24
static int killer[NK], nkill;            // tests that failed recently, re-run first
static int killed(void) {
    for (int a = 0; a < nkill; a++) { int need; if (run(&tests[killer[a]], &need) == 0) return 1; }
    return 0;
}
static void note_fail(int i) {
    for (int a = 0; a < nkill; a++) if (killer[a] == i) return;
    if (nkill < NK) killer[nkill++] = i; else { memmove(killer + 1, killer, (NK - 1) * sizeof(int)); killer[0] = i; }
}
static void go(int i, int halted, int top) {
    if (timeup || found >= limit) return;
    if (killed()) return;
    for (; i < ntests; i++) {
        int need, r = run(&tests[i], &need);
        if (r == 1) continue;
        if (r == 0) { note_fail(i); return; }
        if ((++nodes & 0xfffff) == 0 && (double)clock() / CLOCKS_PER_SEC > deadline) { timeup = 1; return; }
        for (int w = 0; w < K; w++) for (int d = 0; d < 2; d++) for (int n = 0; n < S && n <= top + 1; n++) {
            table[need] = w * 100 + d * 50 + n; go(i, halted, n > top ? n : top);
            if (timeup || found >= limit) { table[need] = -1; return; }
        }
        if (!halted) { table[need] = -2; go(i, 1, top); }
        table[need] = -1; return;
    }
    found++; show();
}

int main(int argc, char **argv) {
    FILE *f = fopen(argv[1], "r"); double secs = atof(argv[2]); limit = atoi(argv[3]);
    memset(table, -1, sizeof table);
    // the sweep and the turn
    table[0 * K + 1] = 1 * 100 + 0 * 50 + 0;   // A0 = 0 L A
    table[0 * K + 2] = 2 * 100 + 0 * 50 + 1;   // A1 = 1 L B
    table[1 * K + 1] = 2 * 100 + 0 * 50 + 1;   // B0 = 1 L B
    table[1 * K + 2] = 1 * 100 + 0 * 50 + 0;   // B1 = 0 L A
    table[2 * K + 0] = 0 * 100 + 0 * 50 + 0;   // R_ = _ L A
    if (argc > 4) {                            // extra fixed entries "s,k,w,d,n" ...
        for (int a = 4; a < argc; a++) { int s, k, w, d, n; sscanf(argv[a], "%d,%d,%d,%d,%d", &s, &k, &w, &d, &n); table[s * K + k] = w * 100 + d * 50 + n; }
    }
    char c;
    while (fscanf(f, " %c", &c) == 1) {
        if (c != 'T') break;
        Test *t = &tests[ntests++]; memset(t, 0, sizeof *t);
        fscanf(f, "%d", &t->len);
        for (int i = 0; i < t->len; i++) { int v; fscanf(f, "%d", &v); t->q[i] = v; }
        fscanf(f, "%d", &t->nops);
        for (int o = 0; o < t->nops; o++) {
            Op *op = &t->ops[o]; fscanf(f, "%d %d", &op->cmd, &op->halt);
            if (!op->halt) { fscanf(f, " E %d", &op->n); for (int i = 0; i < op->n; i++) { int v; fscanf(f, "%d", &v); op->want[i] = v; } }
        }
    }
    int top0 = 2;                              // states named by fixed entries count as named
    for (int a = 0; a < S * K; a++) if (table[a] >= 0 && table[a] % 50 > top0) top0 = table[a] % 50;
    deadline = (double)clock() / CLOCKS_PER_SEC + secs;
    go(0, 0, top0);
    printf("tests %d nodes %lld tables %lld %s\n", ntests, nodes, found, timeup ? "TIME" : "done");
    return 0;
}
