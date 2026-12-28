import sys, itertools, random
sys.path.insert(0, '.')
from systems import Queue, HALT
# For each small program with at least one dead entry, look for initial
# words that survive G generations and have grown.
def probe(name, runs, Lmax, G):
    best = None; count = 0
    for L in range(1, Lmax+1):
        for w in itertools.product((0,1), repeat=L):
            Q = Queue(name, runs, list(w))
            ok = True
            for g in range(G):
                if len(Q) > 20000: break
                if Q.run_pass(): ok = False; break
            if ok and len(Q) > 3*L:
                count += 1
                if best is None: best = (''.join(map(str,w)), len(Q))
    return count, best
for name in ('N1','N0','M0'):
    hits = 0; tried = 0
    for P in range(2, 7):
        for runs in itertools.product(range(4), repeat=P):
            if 0 not in runs or runs[0] != max(runs): continue   # rotations
            tried += 1
            c, b = probe(name, list(runs), 10, 8)
            if c:
                hits += 1
                if hits <= 25: print(name, runs, c, b)
    print(name, 'programs tried', tried, 'with growing survivors', hits)
