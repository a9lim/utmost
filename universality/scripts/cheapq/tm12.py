"""Simulator and decoder for 12-state tables on ais523's register with the
return walk doing the lookahead (cheap-queue.md section 1).

Layout at a turn: blank, pairs `1 b` (last value 1), delimiter 0, gap 1^g,
marker 0, queue cells, blank. The head starts in U on the first marker.
A cycle ends when F0 (the creep turn) hands over to U.
"""
import random

def parse_rows(rows):
    tab = {}
    for s, (e0, e1) in rows.items():
        for b, e in ((0, e0), (1, e1)):
            tab[(s, b)] = None if e == '---' else (int(e[0]), 1 if e[1] == 'R' else -1, e[2])
    return tab

def spec(rows, names):
    return '_'.join(''.join(rows[s]) for s in names)

def enc(bits):
    if len(bits) == 1:
        return list(bits)
    h = len(bits) // 2
    u, v = bits[:h], bits[h:]
    return enc([a ^ b for a, b in zip(u, v)]) + enc(v)

def layout(cmds, gap, qcells):
    """cmds: 1 = pop (W0 exit), 0 = push (U0 exit); register enc(not c) ++ [1]."""
    cells = []
    for b in enc([1 - c for c in cmds]) + [1]:
        cells += [1, b]
    return cells + [0] + [1] * gap + [0] + list(qcells)

def decode(t, start):
    """Decode from the first marker at `start`. Returns (reg, gap, queue cells)."""
    i = start
    reg = []
    while t.get(i, 0) == 1:
        reg.append(t.get(i + 1, 0))
        i += 2
    j = i + 1          # after the delimiter
    g = 0
    while t.get(j, 0) == 1:
        g += 1
        j += 1
    # t[j] is the marker
    hi = max([k for k, v in t.items() if v] + [j])
    return reg, g, [t.get(k, 0) for k in range(j + 1, hi + 1)]

class Halt(Exception):
    pass

def cycle(tab, t, pos, used, maxsteps=10 ** 6):
    """Run from U at pos until F0 -> U. Returns new pos (U on the new first marker)."""
    st = 'U'
    steps = 0
    while True:
        key = (st, t.get(pos, 0))
        used.add(key)
        e = tab[key]
        if e is None:
            raise Halt
        t[pos] = e[0]
        pos += e[1]
        prev = st
        st = e[2]
        steps += 1
        if prev == 'F' and key[1] == 0 and st == 'U':
            return pos, steps
        if steps > maxsteps:
            raise RuntimeError('steps')
