# Pushdown abstraction, left exact (stack), right = window of up to K runs, lengths 1..c (c = ">= c"),
# the last run a lower bound, cells beyond adversarial. Control = (q, s, runs). Reuses poststar from pds.
import sys, itertools
from pds15 import BOT, poststar
def parse(spec):
    T = {}
    for q, part in enumerate(spec.split('_')):
        for s in range(2):
            t = part[3*s:3*s+3]
            T[(q, s)] = None if t[0] == '-' else (int(t[0]), t[1], ord(t[2]) - 65)
    return T
class PDSR:
    def __init__(self, spec, K, c):
        self.T = parse(spec); self.K = K; self.c = c; self.rules = {}
        self.ids = {}; self.inv = []
    def ctl(self, q, s, runs):
        key = (q, s, runs)
        i = self.ids.get(key)
        if i is None: i = len(self.inv); self.ids[key] = i; self.inv.append(key)
        return i
    def dec(self, p): return self.inv[p]
    def pops(self, runs):
        # yields (head symbol, new runs) for moving right onto the nearest cell
        c = self.c
        if not runs:
            for x in (0, 1): yield x, ()
            return
        (x1, l1) = runs[0]
        if len(runs) == 1:
            if l1 > 1: yield x1, ((x1, l1 - 1),)
            else:
                yield x1, ()
            return
        if l1 == c:
            yield x1, ((x1, c),) + runs[1:]
            yield x1, ((x1, c - 1),) + runs[1:]
        elif l1 > 1: yield x1, ((x1, l1 - 1),) + runs[1:]
        else: yield x1, runs[1:]
    def push(self, w, runs):
        if runs and runs[0][0] == w:
            return ((w, min(self.c, runs[0][1] + 1)),) + runs[1:]
        r = ((w, 1),) + runs
        if len(r) > self.K: r = r[:self.K]
        return r
    def rules_for(self, p, g):
        key = (p, g)
        if key in self.rules: return self.rules[key]
        q, s, runs = self.dec(p)
        t = self.T[(q, s)]; out = []
        if t is not None:
            w, d, q2 = t
            if d == 'R':
                for (x, nr) in self.pops(runs):
                    p2 = self.ctl(q2, x, nr)
                    if g == BOT and w == 0: out.append((p2, (BOT,)))
                    else: out.append((p2, (w, g)))
            else:
                nr = self.push(w, runs)
                if g == BOT: out.append((self.ctl(q2, 0, nr), (BOT,)))
                else: out.append((self.ctl(q2, g, nr), ()))
        self.rules[key] = out
        return out
def runs_of(cells, lastlb=True):
    r = []
    for x in cells:
        if r and r[-1][0] == x: r[-1][1] += 1
        else: r.append([x, 1])
    return tuple((x, l) for x, l in r)
