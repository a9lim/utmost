"""Adversarial game at a fixed boundary: a block of cells (initial content W, then blanks) receives at its
top, one at a time, signals a (state A) or B chosen freely, each run until the head leaves the block's top
(the reply) or goes 60 cells past W's end (escape/glide: that branch ends). BFS over block contents;
the most cells the content reaches past W, by number of inputs.  usage: adv.py K M  (all W of K cells)"""
import sys
T = {(0,0):(0,1,0),(0,1):(1,1,1),(1,0):(1,-1,2),(1,1):(0,1,0),(2,0):(1,-1,1),(2,1):(0,-1,3),(3,0):(0,-1,1),(3,1):None}
def feed(c, q, lim):
    t = list(c) + [0] * (lim + 4); p = 0
    for _ in range(200000):
        if p < 0:
            while t and t[-1] == 0: t.pop()
            return tuple(t), 'ABCD'[q]
        if p >= lim: return None, 'deep'
        a = T[(q, t[p])]
        if a is None: return None, 'halt'
        x, d, q = a; t[p] = x; p += d
    return None, 'fuel'
K, M = int(sys.argv[1]), int(sys.argv[2])
import itertools
best = [0] * (M + 1); seen_all = set()
for bits in itertools.product((0, 1), repeat=K):
    W = tuple(bits)
    front = {W}; seen = {W}
    for m in range(1, M + 1):
        nxt = set()
        for c in front:
            for q in (0, 1):           # A or B entering at the top
                c2, r = feed(c, q, K + 40)
                if c2 is None: continue
                if c2 not in seen:
                    seen.add(c2); nxt.add(c2)
                    best[m] = max(best[m], len(c2) - K)
        front = nxt
        if not front: break
print('K', K, 'most depth past the block by inputs:', best[1:])
