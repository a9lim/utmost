import sys, random
from collections import Counter
# T13 0LB---_0LC0RD_1LD1LB_1RB1LA ; A0 0LB A1 halt; B0 0LC B1 0RD; C0 1LD C1 1LB; D0 1RB D1 1LA
T = {(0,0):(0,-1,1),(0,1):None,(1,0):(0,-1,2),(1,1):(0,1,3),(2,0):(1,-1,3),(2,1):(1,-1,1),(3,0):(1,1,1),(3,1):(1,-1,0)}
def run(tape, pos, q, steps):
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
        if pos < lo:   # left frontier visit
            snaps.append((dict(tape), pos, q, lo, hi))
    return snaps, 'fuel'
random.seed(int(sys.argv[1])); cnt = Counter()
for trial in range(int(sys.argv[2])):
    k = random.randint(1, 4); g = int(sys.argv[3])
    cells = [1, 0] * k + [0] + [random.randint(0, 1) for _ in range(random.randint(1, g))]
    tape = {i: v for i, v in enumerate(cells)}
    snaps, res = run(tape, 2 * k, 3, 20000)
    for (ta, pa, qa, loa, hia), (tb, pb, qb, lob, hib) in zip(snaps, snaps[1:]):
        hi = max(hia, hib)
        # compare from the right end leftward: first position (from hi down) where they differ
        d = None
        for i in range(hi, min(loa, lob) - 1, -1):
            if ta.get(i, 0) != tb.get(i, 0): d = (i, ta.get(i, 0), tb.get(i, 0)); break
        if d is None: cnt['same'] += 1
        else: cnt['%d->%d' % (d[1], d[2])] += 1
print(cnt)
def fmtt(t, p, lo, hi):
    lo2 = min(lo, p); hi2 = max(hi, p)
    return ''.join(('[%d]' % t.get(i, 0)) if i == p else str(t.get(i, 0)) for i in range(lo2, hi2 + 1))
random.seed(int(sys.argv[1])); shown = 0
for trial in range(int(sys.argv[2])):
    k = random.randint(1, 4); g = int(sys.argv[3])
    cells = [1, 0] * k + [0] + [random.randint(0, 1) for _ in range(random.randint(1, g))]
    tape = {i: v for i, v in enumerate(cells)}
    snaps, res = run(tape, 2 * k, 3, 20000)
    for j, ((ta, pa, qa, loa, hia), (tb, pb, qb, lob, hib)) in enumerate(zip(snaps, snaps[1:])):
        hi = max(hia, hib)
        for i in range(hi, min(loa, lob) - 1, -1):
            if ta.get(i, 0) != tb.get(i, 0):
                if ta.get(i, 0) == 1 and shown < 6:
                    shown += 1
                    print('visit', j, 'of', len(snaps), 'pos', i, 'hi', hia, hib)
                    print('  ', 'ABCD'[qa], fmtt(ta, pa, loa, hia)); print('  ', 'ABCD'[qb], fmtt(tb, pb, lob, hib))
                break
