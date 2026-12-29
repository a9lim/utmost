import sys
from sim import parse
spec = sys.argv[1]; T = parse(spec)
cfg = sys.argv[2]; cap = int(sys.argv[3])
st, rest = cfg.split(':'); q = ord(st) - 65
cells = []; head = None
for ch in rest:
    if ch == '[': head = len(cells)
    elif ch != ']': cells.append(int(ch))
tape = {j - head: c for j, c in enumerate(cells) if c}; pos = 0
prevd = 0
def walls():
    ks = [k for k, v in tape.items() if v]
    lo, hi = min(ks), max(ks)
    return lo, hi, [i for i in range(lo, hi) if tape.get(i, 0) == tape.get(i + 1, 0)]
for t in range(cap):
    s = tape.get(pos, 0); a = T[(q, s)]
    if a is None: print(t, 'halt'); break
    w, d, q2 = a
    if prevd and d != prevd:
        lo, hi, ws = walls()
        print('%6d %s pos=%d lo=%d hi=%d walls=%s' % (t, 'R>' if prevd == 1 else '<L', pos, lo, hi, ws))
    prevd = d
    if w: tape[pos] = w
    else: tape.pop(pos, None)
    pos += d; q = q2
