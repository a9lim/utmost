import sys, random
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from collections import Counter
T = {(0,0):(0,-1,1),(0,1):None,(1,0):(0,-1,2),(1,1):(0,1,3),(2,0):(1,-1,3),(2,1):(1,-1,1),(3,0):(1,1,1),(3,1):(1,-1,0)}
def run(tape, pos, q, steps, side):
    snaps = []
    for t in range(steps):
        s = tape.get(pos, 0)
        a = T[(q, s)]
        if a is None: return snaps, 'halt'
        w, d, q2 = a
        tape[pos] = w; pos += d; q = q2
        ks = [k for k, v in tape.items() if v]
        if not ks: continue
        lo, hi = min(ks), max(ks)
        if (side == 'L' and pos < lo) or (side == 'R' and pos > hi):
            snaps.append((dict(tape), pos, q, lo, hi, t))
    return snaps, 'fuel'
def cmp_from(ta, tb, rng):
    for i in rng:
        if ta.get(i, 0) != tb.get(i, 0): return (i, ta.get(i, 0), tb.get(i, 0))
    return None
random.seed(int(sys.argv[1])); cnt = Counter()
side = sys.argv[4]
for trial in range(int(sys.argv[2])):
    g = int(sys.argv[3])
    cells = [random.randint(0, 1) for _ in range(random.randint(2, g))]
    tape = {i: v for i, v in enumerate(cells)}
    snaps, res = run(tape, random.randint(0, len(cells) - 1), random.randint(0, 3), 30000, side)
    for j, ((ta, pa, qa, loa, hia, sa), (tb, pb, qb, lob, hib, sb)) in enumerate(zip(snaps, snaps[1:])):
        if j == 0: continue
        if side == 'L':
            fixed = hia == hib
            d = cmp_from(ta, tb, range(max(hia, hib), min(loa, lob) - 1, -1))
        else:
            fixed = loa == lob
            d = cmp_from(ta, tb, range(min(loa, lob), max(hia, hib) + 1))
        key = ('far end fixed' if fixed else 'far end moved', 'same' if d is None else '%d->%d' % (d[1], d[2]))
        cnt[key] += 1
print(res, cnt)
