import sys, random
from sim import *
spec = sys.argv[1]; T = parse(spec); esc = escapes(T, 4)
cfg = sys.argv[2]; cap = int(sys.argv[3]) if len(sys.argv) > 3 else 5000
which = sys.argv[4] if len(sys.argv) > 4 else 'both'
st, rest = cfg.split(':'); q = ord(st) - 65
cells = []; head = None
for ch in rest:
    if ch == '[': head = len(cells)
    elif ch != ']': cells.append(int(ch))
tape = {j - head: c for j, c in enumerate(cells) if c}; pos = 0
prevd = 0
for t in range(cap):
    s = tape.get(pos, 0); a = T[(q, s)]
    if a is None: print(t, 'halt', fmt(q, tape, pos)); break
    w, d, q2 = a
    if prevd and d != prevd and (which == 'both' or (which == 'R' and prevd == 1) or (which == 'L' and prevd == -1)):
        print('%6d %s %s' % (t, 'R>' if prevd == 1 else '<L', fmt(q, tape, pos)))
    prevd = d
    if w: tape[pos] = w
    else: tape.pop(pos, None)
    pos += d; q = q2
