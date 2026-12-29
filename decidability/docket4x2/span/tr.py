#!/usr/bin/env python3
"""tr.py SPEC CONFIG STEPS [every|turns|ext]: trace with absolute cells; 'ext' prints only steps
where the extent (leftmost/rightmost cell visited or nonblank) changes."""
import sys
def parse(spec):
    T = {}
    for q, row in enumerate(spec.split('_')):
        for s in range(2):
            c = row[3*s:3*s+3]
            T[q, s] = None if c[0] == '-' else (int(c[0]), 1 if c[1] == 'R' else -1, ord(c[2]) - 65)
    return T
spec, cfg, steps = sys.argv[1], sys.argv[2], int(sys.argv[3]); mode = sys.argv[4] if len(sys.argv) > 4 else 'every'
T = parse(spec)
q = ord(cfg[0]) - 65; cells = []; head = 0
for ch in cfg[2:]:
    if ch == '[': head = len(cells)
    elif ch != ']': cells.append(int(ch))
tape = {i: c for i, c in enumerate(cells)}; pos = head
lo, hi = 0, len(cells) - 1
def show(t, q, pos):
    a = min([pos, lo] + [k for k, v in tape.items() if v]); b = max([pos, hi] + [k for k, v in tape.items() if v])
    s = ''.join(('[%d]' if i == pos else '%d') % tape.get(i, 0) for i in range(min(a, -6), max(b, len(cells) + 3) + 1))
    print('%6d %c %4d  %s' % (t, 65 + q, pos, s))
mn, mx = pos, pos; prevd = 0
show(0, q, pos)
for t in range(1, steps + 1):
    a = T[q, tape.get(pos, 0)]
    if a is None: print('halt at', t); show(t, q, pos); break
    w, d, q2 = a; tape[pos] = w; pos += d; q = q2
    if mode == 'every' or (mode == 'turns' and d != prevd) or (mode == 'ext' and (pos < mn or pos > mx)):
        show(t, q, pos)
    prevd = d; mn = min(mn, pos); mx = max(mx, pos)
