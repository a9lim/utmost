"""Features that read the side automaton's knowledge of the nearest cell (state-dependent increments)."""
import itertools
from collections import defaultdict
import lplevels as LP
from lplevels import Feats

def nearest_map(k, d, n, K=10):
    """For each side state: its nearest cell if all words reaching it agree ('b' if blank); exact, by search."""
    near = defaultdict(set); near[0].add('b')
    seen = {0}; todo = [0]
    while todo:
        a = todo.pop()
        for x in range(n):
            b = d[a * n + x]
            lab = 'b' if (a == 0 and x == 0) else x
            if lab not in near[b]:
                near[b].add(lab)
                todo.append(b)
    out = {}
    for a in range(k):
        s = near.get(a, set())
        out[a] = next(iter(s)) if len(s) == 1 else (0 if not s else None)
    return out

def dfeats(k, n, dside, which, nearest):
    F = Feats(k, n, dside)
    F.add('seen', lambda a, x, a2, I: {0: 1} if x else {I['seen']: 1})
    F.add('ext', lambda a, x, a2, I: {I['ext']: 1, 0: 1} if x else {I['ext']: 1, I['seen']: 1})
    def known(a): return nearest[a]
    if 'walls' in which:
        for y in range(n):
            def r(a, x, a2, I, y=y):
                nr = known(a)
                assert nr is not None, ('side state with no known nearest cell', a)
                inc = 1 if (x == y and nr == y) else 0   # nr == 'b' never equals y
                return {I['pw%d' % y]: 1, 0: inc}
            F.add('pw%d' % y, r)
    if 'aw' in which:
        # cells nearer the head than the nearest wall (all if none): reset to 1 at a wall, else +1 (seen-gated)
        def r(a, x, a2, I):
            nr = known(a)
            if x == nr: return {0: 1}          # wall: count restarts with this cell
            if x: return {I['aw']: 1, 0: 1}
            return {I['aw']: 1, I['seen']: 1}
        F.add('aw', r)
    if 'awt' in which:
        # per wall type y: cells nearer than the nearest yy wall
        for y in range(n):
            def r(a, x, a2, I, y=y):
                nr = known(a)
                if x == y and nr == y: return {0: 1}
                if x: return {I['at%d' % y]: 1, 0: 1}
                return {I['at%d' % y]: 1, I['seen']: 1}
            F.add('at%d' % y, r)
    if 'cnt' in which:
        for y in range(1, n):
            F.add('cnt%d' % y, lambda a, x, a2, I, y=y: {I['cnt%d' % y]: 1, 0: 1 if x == y else 0})
    return F
