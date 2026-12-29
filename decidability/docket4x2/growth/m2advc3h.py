# C3 against an adversary: tail T (f0 = its far end, fixed); a move is a call F(T[j:])
# for any j <= f0 - JMAX_BACK with T[j-1] = 0 (or j = 0); T is updated in place (the
# output overwrites from j-2, clipped to T).  Breadth-first to a depth; report any nest
# starting past f0 (in T's coordinates) and the reachable tails past f0-3.
import sys, itertools
from collections import Counter
from m2ev import F as Fev, Esc, strip
from m2harm import harmful
sys.setrecursionlimit(100000)
def call(T, j):
    log = []
    try:
        Ty, v = Fev(T[j:], j, log)
    except Esc:
        return None, log, True
    if j >= 2: nT = strip(T[:j-2] + v)
    else: nT = strip(v[2-j:])
    return nT, log, False
def explore(T0, depth, back, cap=200000):
    f0 = len(T0) - 1
    seen = {T0}; frontier = [T0]; bad = []; tails = Counter()
    for d in range(depth):
        nf = []
        for T in frontier:
            for j in range(0, f0 - back + 1):
                if j >= 1 and (j - 1 < len(T) and T[j-1] == 1): continue
                nT, log, esc = call(T, j)
                for o in harmful(log, esc, f0): bad.append((T, j, o))
                if nT is None: continue
                tails[''.join('1' if c else '.' for c in nT[max(0, f0-3):])] += 1
                if nT not in seen:
                    seen.add(nT); nf.append(nT)
                    if len(seen) > cap: return bad, tails, len(seen), 'cap'
        frontier = nf
        if not frontier: break
    return bad, tails, len(seen), 'depth'
if __name__ == '__main__':
    depth = int(sys.argv[1]); back = int(sys.argv[2]); n = int(sys.argv[3])
    worst = []
    for w in itertools.product((0,1), repeat=n):
        if w[-1] != 1: continue
        bad, tails, ns, how = explore(w, depth, back)
        if bad:
            print('BAD', ''.join('1' if c else '.' for c in w), bad[:3]); worst.append(w)
    print('words with a nest past f0:', len(worst))
