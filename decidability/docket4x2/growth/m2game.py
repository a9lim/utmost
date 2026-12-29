# The far-tape game: T a word; a move is a call F(T[j:]) for j in OFFS (the visit
# starting j-2 cells into T, i.e. 2-j cells left of T for j < 2); T becomes the
# output from cell j-2 on, clipped to T's coordinates.  Value = max landings over
# move sequences (escape ends the game, landings before it count).  Explores
# breadth-first to a step budget and reports the best found, and any growth cycle.
import sys
from m2tab import G, strip, s, R
sys.setrecursionlimit(100000)
def move(T, j):
    T = strip(T)
    x = T[j:]
    Ty, v, L, Lam, X = G(x)
    if Ty == 'E':
        return None, X
    # output v covers cells j-2 .. ; in T coordinates
    if j >= 2:
        newT = strip(T[:j-2] + v)
    else:
        newT = strip(v[2-j:])
    return newT, L
def value(T0, OFFS, depth):
    best = 0; seen = {}
    frontier = {strip(T0): 0}
    for d in range(depth):
        nf = {}
        for T, g in frontier.items():
            for j in OFFS:
                nT, L = move(T, j)
                if nT is None:
                    best = max(best, g + L)  # L here is the X before escape
                    continue
                ng = g + L
                best = max(best, ng)
                if nf.get(nT, -99) < ng and seen.get(nT, -99) < ng:
                    nf[nT] = ng
        for T, g in nf.items():
            seen[T] = max(seen.get(T, -99), g)
        frontier = nf
        if not frontier: break
    return best, len(seen), len(frontier)
if __name__ == '__main__':
    OFFS = [int(c) for c in sys.argv[1]]
    depth = int(sys.argv[2])
    for w in sys.argv[3:]:
        T = tuple(int(c) for c in w.replace('.', '0'))
        print(w, R(T), value(T, OFFS, depth))
