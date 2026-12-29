import sys
from pds15 import BOT, poststar
from pdsr import PDSR
spec = '0RA0RB_1LB0LC_0LD---_1RA1LA'
K = int(sys.argv[1]); c = int(sys.argv[2])
A, B, C, D = 0, 1, 2, 3
def reach(P, starts):
    rel, rel_from, eps_into, F = poststar(P, starts)
    ctls = set(t[0] for t in rel if isinstance(t[0], int))
    er = set(); el = set()
    for p in ctls:
        q, s, runs = P.dec(p)
        if q == C and s == 0 and (BOT, F) in rel_from[p] and (not runs or runs[0][0] == 0): er.add(runs)
        if q == B and s == 0 and (len(runs) == 0 or (len(runs) == 1 and runs[0][0] == 0)): el.add(runs)
    return er, el
def er_start(P, runs):
    # ER config with right runs `runs` (first run is 0s, including the cell right of the head). Step: C on 0 -> 0 L D.
    nr = P.push(0, runs)
    return [(P.ctl(D, 0, nr), (BOT,))]
P = PDSR(spec, K, c)
er0, el0 = reach(P, er_start(P, ((0, 1),)))
print('level0 ->', len(er0), 'ER', sorted(er0), 'EL', sorted(el0))
seen = {}
frontier = sorted(er0)
lvl = 1
while frontier and lvl < 8:
    nxt = set()
    for w in frontier:
        P = PDSR(spec, K, c)
        er, el = reach(P, er_start(P, w))
        seen[w] = (er, el)
        print('  L%d %s -> ER %s EL %s' % (lvl, w, sorted(er), sorted(el)), flush=True)
        for x in er:
            if x not in seen: nxt.add(x)
    frontier = sorted(nxt); lvl += 1
