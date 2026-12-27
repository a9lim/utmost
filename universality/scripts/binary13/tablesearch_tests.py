#!/usr/bin/env python3
"""Test files for tablesearch.c: the parity queue as a pop and two half sweeps.

Notes: ../../13x2.md section 6.6.

A test is a queue with an odd number of zeros and up to five commands, the
first a pop and every push after a pop, as upstream's programs have them. A
push is two sweeps; the tape is compared with the parity queue after every
whole command, and between the two sweeps of a push only the layout is
checked. Each sweep may take as many steps as the same sweep of the table
without a halt (FH73, T37PQ) plus SLACK.

    python3 tablesearch_tests.py 73 <slack> <dir>      16 files, (7, 3) on the layout of FOLD
    python3 tablesearch_tests.py control73 0 <dir>     the same without a halt
    python3 tablesearch_tests.py 37 <slack> <dir>      4 files, (3, 7) on the layout of X37
    python3 tablesearch_tests.py control37 0 <dir>

    cc -O2 -o tablesearch tablesearch.c
    ./tablesearch <file> <seconds> <most tables to print>
    NOHALT=1 ./tablesearch <control file> 200 5        # finds FH73 with E and F exchanged

Halt rules: `empty`, the pop that finds the queue empty halts; `last`, the
pop that takes the last bit halts; `never`, no test reaches either.
"""
import itertools
import os
import sys

A, B, C, D, E, F, G = range(7)


def programs(rule, maxcells=3, maxlen=5):
    out = []
    for n in range(1, maxcells + 1):
        for cells in itertools.product((0, 1), repeat=n):
            if sum(cells) % 2 == 0:
                continue
            q0 = [b for c in cells for b in ([0, 1] if c else [1])]
            for m in range(1, maxlen + 1):
                for cmds in itertools.product('Pp', repeat=m):       # P pop, p push
                    if cmds[0] != 'P':
                        continue
                    if any(cmds[i] == 'p' and cmds[i - 1] != 'P' for i in range(1, m)):
                        continue
                    q, steps, ok, halted = list(q0), [], True, False
                    for c in cmds:
                        if halted:
                            ok = False
                            break
                        if c == 'P':
                            if (rule == 'empty' and not q) or (rule == 'last' and len(q) == 1):
                                steps.append(('P', 'halt'))
                                halted = True
                                continue
                            if not q or (rule == 'never' and len(q) == 1):
                                ok = False
                                break
                            q = q[1:]
                            steps.append(('P', list(q)))
                        else:
                            if not q:
                                ok = False
                                break
                            q = q + ([1, 0, 1] if q.count(0) % 2 == 0 else [0, 1, 0, 1])
                            steps.append(('H', None))
                            steps.append(('H', list(q)))
                    if ok:
                        out.append((q0, steps))
    out.sort(key=lambda t: (len(t[1]), len(t[0])))
    return out


def words(q):
    """Bits to word cells, 0 for `1` and 1 for `0 1`."""
    out, i = [], 0
    while i < len(q):
        if q[i] == 1:
            out.append(0)
            i += 1
        else:
            out.append(1)
            i += 2
    return out


def write(path, header, fixed, tests, enc, start, budget):
    with open(path, 'w') as f:
        f.write(header + '\n')
        for entry in fixed:
            f.write('F ' + ' '.join(map(str, entry)) + '\n')
        for q0, steps in tests:
            tape = enc(q0, True)
            f.write(f"T {len(tape)} {' '.join(map(str, tape))} {len(steps)}\n")
            pops, qlen = 0, len(q0)
            for cmd, want in steps:
                b = budget(cmd, pops, qlen)
                if cmd == 'P':
                    pops += 1
                    qlen -= 1
                if want == 'halt':
                    f.write(f'O {start[cmd]} 1 {b} -1\n')
                elif want is None:
                    qlen += 2
                    f.write(f'O {start[cmd]} 0 {b} -1\n')
                else:
                    w = enc(want, False)
                    qlen = len(want)
                    f.write(f"O {start[cmd]} 0 {b} {len(w)} {' '.join(map(str, w))}\n")
    return path


# (7, 3): rows A and B, and what C and D do on a register cell
SWEEP73 = [(A, 0, 0, 1, C), (A, 1, 1, 0, A), (A, 2, 2, 0, B), (B, 0, 0, 1, D), (B, 1, 2, 0, B), (B, 2, 1, 0, A)]
CARRIERS = {'tog0': {(C, 1): D, (C, 2): C, (D, 1): C, (D, 2): D},      # FH73
            'none': {(C, 1): C, (C, 2): C, (D, 1): D, (D, 2): D},      # N1
            'tog1': {(C, 1): C, (C, 2): D, (D, 1): D, (D, 2): C},
            'both': {(C, 1): D, (C, 2): D, (D, 1): C, (D, 2): C}}


def gen73(out, rule, carriers, one, slack):
    """Cell 0 stands for the register; two popped cells, the separator, the queue as bits."""
    zero = 3 - one

    def enc(q, whole):
        body = [one if b else zero for b in q]
        return ([9, 1, 1, 0] + body) if whole else body

    fixed = SWEEP73 + [(st, sym, sym, 1, nxt) for (st, sym), nxt in CARRIERS[carriers].items()]
    return write(os.path.join(out, f't73_{rule}_{carriers}_{one}.txt'), 'N 7 3 0 3', fixed, programs(rule), enc,
                 {'P': D, 'H': C},
                 lambda cmd, pops, q: (3 + pops + 2 + slack) if cmd == 'P' else 2 * q + 3 + pops + 4 + slack)


REG37 = [(0, 0, 0, 1, 1), (0, 1, 1, 0, 0), (0, 2, 2, 0, 0), (1, 1, 1, 1, 1), (1, 2, 2, 1, 2), (2, 1, 2, 1, 2), (2, 2, 1, 1, 1)]


def gen37(out, rule, as_words, slack):
    """Cell 0 stands for the register; the first cell of the queue in upper case."""
    def enc(q, whole):
        body = [3 + c for c in (words(q) if as_words else [1 - b for b in q])]
        if body:
            body[0] += 2
        return ([9] + body) if whole else body

    return write(os.path.join(out, f't37_{rule}_{"words" if as_words else "bits"}.txt'), 'N 3 7 1 2', REG37,
                 programs(rule), enc, {'P': 2, 'H': 1},
                 lambda cmd, pops, q: (2 * pops + 4 + slack) if cmd == 'P' else 2 * (pops + q) + 4 + slack)


def main():
    which, slack, out = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    os.makedirs(out, exist_ok=True)
    if which == 'control73':
        print(gen73(out, 'never', 'tog0', 2, slack))
    elif which == 'control37':
        print(gen37(out, 'never', True, slack))
    elif which == '73':
        for rule in ('empty', 'last'):
            for carriers in CARRIERS:
                for one in (2, 1):
                    print(gen73(out, rule, carriers, one, slack))
    else:
        for rule in ('empty', 'last'):
            for as_words in (True, False):
                print(gen37(out, rule, as_words, slack))


if __name__ == '__main__':
    main()
