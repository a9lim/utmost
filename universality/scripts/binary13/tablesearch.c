// Lazy search for a table that passes local tests of the parity queue.
// Notes: ../../13x2.md section 6.6. Test files: tablesearch_tests.py.
//
//   cc -O2 -o tablesearch tablesearch.c
//   ./tablesearch <file> <seconds> <most tables to print>
//   NOHALT=1 ./tablesearch <file> ...      also accept tables without a halt
//
// An entry is chosen only when a test first reads it: 2 * symbols * states
// actions, and the halt once. A state no entry has named yet may only be the
// lowest such.
//
// File: "N states symbols mode top" (top: the highest state already named),
// then "F state symbol write right next" (fixed entries), then tests:
// "T len cells... nops" and nops lines "O start halt budget n cells...".
//   mode 0: a sweep starts on the first blank right of cell 0; after a whole
//           command cells 1.. are 1* 0 queue 0*
//   mode 1: a sweep starts on cell 1; after a whole command cells 1.. are
//           3* queue 0*, the first cell of the queue 5 or 6
//   n < 0:  between the two sweeps of a push only that layout is checked
// A sweep ends when the head reaches cell 0, which must be in state 0, within
// its budget of steps; halt = 1 says the sweep has to halt.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#define MAXT 4096
#define MAXOPS 12
#define TAPE 64
typedef struct { int start, halt, budget, n; unsigned char want[TAPE]; } Op;
typedef struct { int len; unsigned char tape[TAPE]; int nops; Op ops[MAXOPS]; } Test;
static Test tests[MAXT]; static int ntests, S, K, mode;
static short table[64];            // -1 unknown, -2 halt, else write*100 + dir*50 + next  (dir 1 = right)
static long long nodes, found; static int limit; static double deadline;
static int run(const Test *t, int *need) {       // 0 fail, 1 ok, 2 need
    unsigned char tape[TAPE]; memcpy(tape, t->tape, TAPE);
    for (int o = 0; o < t->nops; o++) {
        const Op *op = &t->ops[o];
        int head = 1;
        if (mode == 0) while (tape[head] != 0) head++;
        int state = op->start, steps = 0, budget = op->budget;
        while (head != 0) {
            int key = state * K + tape[head], a = table[key];
            if (a == -1) { *need = key; return 2; }
            if (a == -2) return op->halt ? 1 : 0;
            tape[head] = a / 100; head += (a / 50) % 2 ? 1 : -1; state = a % 50;
            if (++steps > budget || head >= TAPE - 2) return 0;
        }
        if (state != 0 || op->halt) return 0;
        if (op->n < 0) {                       // between two half sweeps: the layout only
            if (mode == 0) {
                int j = 1; while (tape[j] == 1) j++;
                if (tape[j] != 0) return 0;
                j++; while (tape[j]) j++;
                for (int i = j; i < TAPE; i++) if (tape[i]) return 0;
            }
            if (mode == 1) {
                int j = 1; while (tape[j] == 3) j++;
                if (tape[j] != 5 && tape[j] != 6) return 0;
                j++; while (tape[j] == 3 || tape[j] == 4) j++;
                for (int i = j; i < TAPE; i++) if (tape[i]) return 0;
            }
            continue;
        }
        int j = 1;
        if (mode == 0) { while (tape[j] == 1) j++; if (tape[j] != 0) return 0; j++; }
        if (mode == 1) { while (tape[j] == 3) j++; }
        for (int i = 0; i < op->n; i++) if (tape[j + i] != op->want[i]) return 0;
        for (int i = j + op->n; i < TAPE; i++) if (tape[i]) return 0;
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
    printf("\n");
}
static int timeup;
static void go(int i, int halted, int top) {
    if (timeup || found >= limit) return;
    for (; i < ntests; i++) {
        int need, r = run(&tests[i], &need);
        if (r == 1) continue;
        if (r == 0) return;
        if ((++nodes & 0xfffff) == 0 && (double)clock() / CLOCKS_PER_SEC > deadline) { timeup = 1; return; }
        for (int w = 0; w < K; w++) for (int d = 0; d < 2; d++) for (int n = 0; n < S && n <= top + 1; n++) {
            table[need] = w * 100 + d * 50 + n; go(i, halted, n > top ? n : top);
        }
        if (!halted) { table[need] = -2; go(i, 1, top); }
        table[need] = -1; return;
    }
    if (halted || getenv("NOHALT")) { found++; show(); }
}
int main(int argc, char **argv) {
    FILE *f = fopen(argv[1], "r"); double secs = atof(argv[2]); limit = atoi(argv[3]);
    char c; memset(table, -1, sizeof table);
    int top0; fscanf(f, " N %d %d %d %d", &S, &K, &mode, &top0);
    while (fscanf(f, " %c", &c) == 1) {
        if (c == 'F') { int s, k, w, d, n; fscanf(f, "%d %d %d %d %d", &s, &k, &w, &d, &n); table[s * K + k] = w * 100 + d * 50 + n; }
        else if (c == 'T') {
            Test *t = &tests[ntests++]; memset(t, 0, sizeof *t); fscanf(f, "%d", &t->len);
            for (int i = 0; i < t->len; i++) { int v; fscanf(f, "%d", &v); t->tape[i] = v; }
            fscanf(f, "%d", &t->nops);
            for (int o = 0; o < t->nops; o++) {
                Op *op = &t->ops[o]; fscanf(f, " O %d %d %d %d", &op->start, &op->halt, &op->budget, &op->n);
                for (int i = 0; i < op->n; i++) { int v; fscanf(f, "%d", &v); op->want[i] = v; }
            }
        }
    }
    deadline = (double)clock() / CLOCKS_PER_SEC + secs;
    go(0, 0, top0);
    printf("tests %d nodes %lld tables-with-halt %lld %s\n", ntests, nodes, found, timeup ? "TIME" : "done");
    return 0;
}
