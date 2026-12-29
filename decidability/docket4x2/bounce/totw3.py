import sys, random
from sim import *
from collections import Counter
T = parse(sys.argv[1]); K = 600
def tot(tape):
    return sum(1 for i in range(-K, K) if tape.get(i, 0) == tape.get(i + 1, 0))
random.seed(5); ch = Counter(); ex = {}
for trial in range(int(sys.argv[2])):
    L = random.randint(2, 30)
    tape = {i: 1 for i in range(L) if random.random() < 0.5}
    q = random.randrange(4); pos = random.randrange(L)
    lastd = None; w = None; evs = ''; start = None
    for t in range(4000):
        s = tape.get(pos, 0); a = T[(q, s)]
        if a is None: break
        d = a[1]
        sweep = (lastd == d == 1 and (q, s) in ((3, 0), (1, 1))) or (lastd == d == -1 and (q, s) in ((1, 0), (2, 1)))
        if sweep:
            w2 = tot(tape)
            if w is not None and evs:
                ch[(evs, w2 - w)] += 1; ex.setdefault((evs, w2 - w), start)
            w = w2; evs = ''
        else:
            if not evs: start = fmt(q, tape, pos)
            evs += chr(65 + q) + str(s)
        lastd = d; q, pos = step(T, q, tape, pos)
        if abs(pos) > K - 5: break
for k, v in sorted(ch.items()): print(v, k, ex[k])
