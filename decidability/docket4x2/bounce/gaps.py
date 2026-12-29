import sys, random
from sim import *
from domlib import dominfo
from collections import Counter
T = parse(sys.argv[1])
def meas(tape):
    d, w = dominfo(tape)
    W = len(w); int1 = sum(1 for x in d[1:-1] if x == 1)
    return dict(W=W, Wp=W - int1)
random.seed(int(sys.argv[3])); gaps = {k: Counter() for k in ('W', 'Wp')}; worst = {}
for trial in range(int(sys.argv[2])):
    L = random.randint(4, 60)
    tape = {i: 1 for i in range(L) if random.random() < 0.5}
    q = random.randrange(4); pos = random.randrange(L); cfg = fmt(q, tape, pos)
    lastd = None; best = None; since = {k: 0 for k in gaps}; mins = None
    for t in range(60000):
        s = tape.get(pos, 0); a = T[(q, s)]
        if a is None: break
        if lastd == 1 and (q, s) == (1, 0):
            m = meas(tape)
            if mins is None: mins = dict(m)
            if m['W'] == 0: break
            for k in gaps:
                if m[k] < mins[k]:
                    gaps[k][since[k]] += 1
                    if since[k] > worst.get(k, (0,))[0]: worst[k] = (since[k], cfg, t)
                    mins[k] = m[k]; since[k] = 0
                else: since[k] += 1
        lastd = a[1]; q, pos = step(T, q, tape, pos)
for k in gaps: print(k, sorted(gaps[k].items()), worst.get(k))
