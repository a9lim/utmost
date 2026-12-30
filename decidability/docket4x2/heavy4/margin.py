#!/usr/bin/env python3
"""margin.py MACHINE SIDE A [CAP]: is the frontier margin closed under ARBITRARY visits? The
margin is the last A cells of the word and the blanks past it; a visit enters its first cell
in any state a right move enters and runs until it steps back left out of the margin. Start
from every A-cell ending of a word (and the shorter words), close under visits, report the
furthest cell any visit reaches (relative to the margin's first cell) and whether any visit
fails to come back within the step cap (heavy4)."""
import sys, itertools
sys.path.insert(0, '.')
from probe import reflect, parse
m, side, A = sys.argv[1], sys.argv[2], int(sys.argv[3])
cap = int(sys.argv[4]) if len(sys.argv) > 4 else 100000
if side == 'L': m = reflect(m)
T = parse(m)
qin = sorted({t[2] for t in T.values() if t is not None and t[1] > 0})
def norm(cells):
    cells = list(cells)
    while cells and cells[-1] == 0: cells.pop()
    return tuple(cells)
start = set()
for L in range(0, A + 1):
    for bits in itertools.product((0, 1), repeat=L):
        start.add(norm(bits))       # margins of words of at most A cells: offset handled by blank prefix
seen = set(start); todo = list(start); far = 0; bad = []; outs = {}
while todo:
    w = todo.pop()
    for q in qin:
        tape = dict(enumerate(w)); pos = 0; qq = q; ok = False
        for t in range(cap):
            tr = T[qq, tape.get(pos, 0)]
            if tr is None: ok = 'halt'; break
            wr, d, qq = tr; tape[pos] = wr; pos += d; far = max(far, pos)
            if pos < 0: ok = 'back'; break
        if not ok: bad.append((w, q)); continue
        if ok == 'back':
            hi = max(list(tape) + [0])
            nw = norm(tape.get(x, 0) for x in range(hi + 1))
            outs.setdefault((w, q), (nw, 'ABCD'[qq]))
            if nw not in seen:
                seen.add(nw); todo.append(nw)
                if len(seen) > 5000: print('too many margins'); sys.exit()
print(m, 'A=%d' % A, 'margins', len(seen), 'furthest', far, 'longest margin', max(len(s) for s in seen), 'stuck', len(bad), bad[:3])
