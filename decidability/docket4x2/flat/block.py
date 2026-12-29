# Adversarial right-end block model: the last K cells of the tape are tracked exactly; whenever the head
# leaves them to the left, it may come back in phase D or C at any later time (the outside is arbitrary).
# Count the most extensions (C on the right blank, not after 111) a run can make after a first one.
import sys, functools
M = sys.argv[1]; K = int(sys.argv[2])
def parse(m):
    T = {}
    for q, row in enumerate(m.split('_')):
        for s in range(2):
            c = row[3*s:3*s+3]
            T[q, s] = None if c[0] == '-' else (int(c[0]), -1 if c[1] == 'L' else 1, ord(c[2]) - 65)
    return T
T = parse(M)
A, B, C, D = range(4)
sys.setrecursionlimit(100000)
# block state: tuple of K cells (index 0 leftmost), head position inside (0..K-1) or K (= on the blank just
# right of the block), state q. Running inside until: exit left (head at -1) -> returns 'exit' with the block;
# EXT: head at K in state C reading blank with block not ending 111 -> counts, then the block shifts.
def run_inside(block, pos, q, budget=10000):
    """Simulate; return list of events: ('exit', block) | ('ext', block_after_shift, pos, q) | ('settle',)."""
    blk = list(block)
    for t in range(budget):
        if pos == -1: return ('exit', tuple(blk))
        if pos == len(blk):  # on the blank right of the block
            if q == D: return ('settle',)            # D glider
            if q == C:
                if blk[-1] and blk[-2] and blk[-3]: return ('settle',)   # cycler (N)
                return ('ext', tuple(blk), pos, q)
            # A or B on the right blank (only at starts)
            x = 0
        else:
            x = blk[pos]
        tr = T[q, x]
        if tr is None: return ('settle',)
        w, d, q2 = tr
        if pos == len(blk): blk.append(w)
        else: blk[pos] = w
        pos += d; q = q2
        if len(blk) > K:   # keep the last K cells: shift
            blk = blk[1:]; pos -= 1
    return ('loop',)
@functools.lru_cache(maxsize=None)
def best(block, pos, q, depth=0):
    """Most extensions from this block state (head inside or at the blank); adversary chooses re-entries."""
    ev = run_inside(block, pos, q)
    if ev[0] == 'settle': return 0
    if ev[0] == 'loop': return 99
    if ev[0] == 'ext':
        blk = ev[1]
        # take the extension step: C on blank writes per T, moves
        w, d, q2 = T[C, 0]
        blk2 = list(blk) + [w]; p2 = len(blk); q = q2; p2 += d
        blk2 = blk2[1:]; p2 -= 1
        if depth > 30: return 99
        return 1 + best(tuple(blk2), p2, q, depth + 1)
    # exit: adversary re-enters at 0 in phase D or C, or never (0)
    blk = ev[1]
    r = 0
    for e in (D, C):
        key = (blk, e)
        if key in visiting: return 99   # a loop of exits/entries without extension: no extension gained
        visiting.add(key)
        r = max(r, best(blk, 0, e, depth))
        visiting.discard(key)
    return r
visiting = set()
from itertools import product
worst = 0; ex = None; hist = {}
for w in product((0, 1), repeat=K - 1):
    blk = tuple(w) + (1,)   # after EXT1: C wrote 1 at the old blank; A now at K-2
    w0, d0, q0 = T[C, 0]
    v = best(blk, K - 1 + d0, q0)
    hist[v] = hist.get(v, 0) + 1
    if v > worst: worst, ex = v, w
print('K', K, 'most extensions after the first:', worst, 'example', ex, hist)
