#!/usr/bin/env python3
"""R110T35: Rule 110 with R110H6's halting event at (3, 5).

R110F's pass (states A B C) with its return state D folded into A by
phases: the pass reads cells as a0 = 1, a1 = 2 and writes b0 = 3, b1 = 4, and
A walks back over b-cells turning them into a-cells.  A pass that ends in B
(the old row ended 0 1) walks back through C and B, which look at the new
cell N-2 (= the old cell N-3) and halt on a 1: the old row ended 1 0 1.

Checked here against Rule 110 itself (`next`: cells -1 .. n-1, as in
lean/Universality/R110.lean) on random words with a wall (ending in 1, at
least three cells): every round's word, and the round in which it halts.
"""
import random
import sys

R110T35 = '0RA3RA4RB1LA2LA_2LC4RA4RC1LA---_2LA4RA3RC---2LB'


def parse(spec):
    tab = {}
    for q, row in enumerate(spec.split('_')):
        for a in range(len(row) // 3):
            e = row[3 * a: 3 * a + 3]
            tab[(q, a)] = None if e == '---' else (int(e[0]), 1 if e[1] == 'R' else -1, ord(e[2]) - 65)
    return tab


def rule(l, c, r):
    return int((c and not l) or (c != r))


def nxt(x):
    """Rule 110 on Z with zeros outside: the cells -1 .. n-1 of the next row."""
    p = [0, 0] + x + [0]
    return [rule(p[i], p[i + 1], p[i + 2]) for i in range(len(x) + 1)]


def ends101(x):
    return x[-3:] == [1, 0, 1]


def run(tab, x, rounds, fuel=10 ** 7):
    """Yield the word at each return to (A, first cell), or 'halt'."""
    tape = {i: 1 + b for i, b in enumerate(x)}
    head, state = 0, 0
    steps = 0
    seen = {}
    while True:
        a = tape.get(head, 0)
        e = tab[(state, a)]
        seen[(state, a)] = seen.get((state, a), 0) + 1
        if e is None:
            yield ('halt', seen)
            return
        w, m, q = e
        tape[head] = w
        prev = head
        head += m
        state = q
        steps += 1
        if steps > fuel:
            raise RuntimeError('fuel')
        if state == 0 and m == 1 and a == 0:
            # the turn at the left end: head on the first cell in A
            cells = []
            i = head
            while tape.get(i, 0) != 0:
                cells.append(tape[i])
                i += 1
            yield (cells, seen)
            rounds -= 1
            if rounds == 0:
                return


def check(seed=110, trials=3000, rounds=200):
    tab = parse(R110T35)
    rnd = random.Random(seed)
    halts = agree = 0
    seen_all = {}
    for _ in range(trials):
        n = rnd.randint(3, 30)
        x = [rnd.randint(0, 1) for _ in range(n - 1)] + [1]
        if rnd.random() < 0.3:
            x[-3:] = [rnd.randint(0, 1), 0, 1]   # more halting cases
        ref = x
        gen = run(tab, x, rounds)
        k = 0
        while True:
            if ends101(ref):
                res = next(gen)
                assert res[0] == 'halt', ('expected halt', x, k, res[0])
                halts += 1
                seen_all.update(res[1])
                break
            res = next(gen, None)
            if res is None:
                agree += 1
                break
            cells, seen = res
            seen_all.update(seen)
            ref = nxt(ref)
            assert cells and all(c in (1, 2) for c in cells), ('phase', x, k, cells)
            assert [c - 1 for c in cells] == ref, ('row', x, k, cells, ref)
            k += 1
            if k == rounds:
                agree += 1
                break
    unread = sorted(set(tab) - set(seen_all))
    print(f'{trials} words: {halts} halt in the round whose row ends 1 0 1, '
          f'{agree} agree with Rule 110 for {rounds} rounds; entries never read: {unread}')


if __name__ == '__main__':
    check(*map(int, sys.argv[1:]))
