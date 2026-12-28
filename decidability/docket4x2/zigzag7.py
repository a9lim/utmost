#!/usr/bin/env python3
"""Zigzag 7 (0LB1LC_1LA0RD_1LB---_1RB0RB): the visit as one function, the walk, the glider.
Notes: ../targets/4x2-zigzag7.md.

Words are left words, nearest cell first, with the blank end below the last cell.
python3 zigzag7.py check L   -- sigma against simulation on every word up to L cells
python3 zigzag7.py walk L    -- the walk over blanks from every word up to L cells
python3 zigzag7.py random N  -- the walk from N random words of 16 to 80 cells
"""
import sys, itertools, random
SPEC = '0LB1LC_1LA0RD_1LB---_1RB0RB'
T = {}
for q, row in enumerate(SPEC.split('_')):
    for s in range(2):
        c = row[3*s:3*s+3]
        T[(q, s)] = None if c[0] == '-' else (int(c[0]), -1 if c[1] == 'L' else 1, ord(c[2]) - 65)

def visit(q, w):
    """simulate a visit to the left from state q onto the top of w: 'H', 'E' (reads past the
    last cell: from there it runs left over blanks for ever) or (exit state, word left)"""
    tape = list(w); pos = 0
    while True:
        if pos >= len(tape): return 'E'
        a = T[(q, tape[pos])]
        if a is None: return 'H'
        tape[pos] = a[0]; pos -= a[1]; q = a[2]
        if pos < 0: return ('ABCD'[q], tuple(tape))

def swap(s): return 'B' if s == 'D' else 'D'

def sigma(w):
    """the visit from A, by its equations"""
    if len(w) < 2: return 'E'
    if w[0] == 1:
        if w[1] == 1: return 'H'
        if len(w) < 3: return 'E'
        if w[2] == 1: return ('D', (0, 0, 0) + w[3:])
        r = sigma(w[3:])
        if isinstance(r, str): return r
        return (swap(r[0]), (0, 0, 0) + r[1])
    if w[1] == 1: return ('B', (1, 0) + w[2:])
    r = sigma(w[2:])
    if isinstance(r, str): return r
    if r[0] == 'B': return ('B', (1, 0) + r[1])
    r2 = sigma((0,) + r[1])
    if isinstance(r2, str): return r2
    return (swap(r2[0]), (0,) + r2[1])

def phi(w):
    """B on a blank right of everything, left word w: the next such arrival, or 'H' / 'E'"""
    r = sigma(w)
    if isinstance(r, str): return r
    return (0,) + r[1] if r[0] == 'D' else (1, 0) + r[1]

GLIDER = ((1, 0, 1, 0, 1, 0, 1), (0, 0, 0, 0, 0, 1, 0, 1), (0, 0, 1, 0, 1, 0, 1))
def in_glider(w): return any(w[:len(g)] == g for g in GLIDER)

def resolve(w, cap=200):
    k = 0
    while k < cap and not in_glider(w):
        w = phi(w); k += 1
        if isinstance(w, str): return w, k
    return ('G' if in_glider(w) else '?'), k

if __name__ == '__main__':
    mode, n = sys.argv[1], int(sys.argv[2])
    if mode == 'check':
        bad = 0
        for L in range(n + 1):
            for w in itertools.product((0, 1), repeat=L):
                if visit(0, w) != sigma(w): bad += 1
        print('sigma vs simulation, words up to', n, 'cells: disagreements', bad)
    elif mode == 'walk':
        from collections import Counter
        cnt = Counter(); worst = 0
        for L in range(n + 1):
            for w in itertools.product((0, 1), repeat=L):
                r, k = resolve(w); cnt[r] += 1; worst = max(worst, k)
        print(dict(cnt), 'most steps', worst)
    elif mode == 'random':
        random.seed(0); worst = 0; bad = 0
        for _ in range(n):
            w = tuple(random.randint(0, 1) for _ in range(random.randint(16, 80)))
            r, k = resolve(w); worst = max(worst, k); bad += r == '?'
        print('unresolved', bad, 'most steps', worst)
    # glider check: each glider prefix goes to a glider prefix, whatever follows it
    for g in GLIDER:
        outs = {phi(g + x)[:8] for L in range(6) for x in itertools.product((0, 1), repeat=L)}
        assert all(in_glider(o) for o in outs), g
