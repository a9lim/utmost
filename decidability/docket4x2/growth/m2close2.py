# Reachability closure of tails (tape from f0 - W on) from S0 = every word of W+1 cells
# ending in 1, under moves = one complete call F at a position j of an arbitrary left
# context c (|c| <= CL; j = 0 or c[j-1] = 0), writes clipped to the context.  Sound
# over-approximation of what real visits do to the cells from f0 - W on (notes 4x2-growth.md
# section 6).  Reports harmful nests past f0 (m2harm) and the size / max length of the set.
import sys, itertools
from collections import Counter
from m2ev import F as Fev, Esc, strip
from m2harm import harmful
sys.setrecursionlimit(100000)
def moves(t, W, CL):
    for cl in range(0, CL + 1):
        for c in itertools.product((0, 1), repeat=cl):
            w = c + t; f0 = cl + W
            for j in range(0, cl + 1):
                if j >= 1 and w[j - 1] == 1: continue
                log = []
                try:
                    Ty, v = Fev(w[j:], j, log); esc = False
                except Esc:
                    esc = True
                h = harmful(log, esc, f0)
                if esc: yield None, h, (c, j); continue
                out = strip((w[:j - 2] if j >= 2 else ()) + (v if j >= 2 else v[2 - j:]))
                yield tuple(out[cl:]), h, (c, j)
if __name__ == '__main__':
    W, CL, CAP = map(int, sys.argv[1:4])
    S0 = [t for t in itertools.product((0, 1), repeat=W + 1) if t[-1] == 1]
    seen = set(S0); frontier = list(S0); bad = []; it = 0
    while frontier and len(seen) < CAP:
        it += 1; nf = []
        for t in frontier:
            for nt, h, how in moves(t, W, CL):
                if h: bad.append((t, how, h))
                if nt is not None and nt not in seen:
                    seen.add(nt); nf.append(nt)
        frontier = nf
        ml = max(len(t) for t in seen)
        print('round', it, 'set', len(seen), 'new', len(nf), 'max len', ml, 'bad', len(bad), flush=True)
    for b in bad[:10]: print('BAD', b)
    if not frontier: print('CLOSED')
