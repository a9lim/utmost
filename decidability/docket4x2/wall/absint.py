#!/usr/bin/env python3
"""absint.py: abstract excursion summaries (least fixpoint) and the overshoot bound they prove.

    absint.py MACHINE SIDE [-K K] [-k k] [-E EMAX] [-v]

SIDE L reflects first (the region is right of the wall). A type of a region word is the word itself
while it has at most K cells, else ('F', its last K cells). A key is (ctx, type, q): ctx the k cells
left of the excursion's first cell (they stay frozen during it), q the entry state. The summary of a
key is a set of outcomes, H (halt), S (enters a free-left pattern of evtc's closed set) or
(R, exit state, type left behind), and C, the most the head goes past the region's end (relative to
max(|w|, 1) cells), computed as the least fixpoint of the abstract run at the excursion's first cell
with sub-excursions replaced by the summaries of their keys. The least fixpoint is sound for every
excursion that ends (by induction on its length) and C bounds the head of every excursion until it
ends or settles (same induction, the running sub-excursion included). Roots: every ctx, the blank
type, every entry state, closed under the types root excursions leave.
Printed: keys, the root types, C over the roots, and whether any root outcome is unbounded.
"""
import sys, os, re, itertools
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'steppot2'))
import ret, region

a = sys.argv[1:]; m = a.pop(0); side = a.pop(0)
K = int(a[a.index('-K') + 1]) if '-K' in a else 4
k = int(a[a.index('-k') + 1]) if '-k' in a else 3
EMAX = int(a[a.index('-E') + 1]) if '-E' in a else 12
verbose = '-v' in a
if side == 'L': m = ret.reflect_machine(m)
T = region.parse(m); closed = ret.closed_for(m)
qin = sorted({t[2] for t in T.values() if t is not None and t[1] > 0})
nq = len(m.split('_'))

def trim(w):
    w = list(w)
    while w and w[-1] == 0: w.pop()
    return tuple(w)

def delta(s, tau):
    if tau[:1] == ('F',): return tau
    u = trim((s,) + tau)
    return u if len(u) <= K else ('F', u[-K:])

def decomps(tau):
    if tau[:1] == ('F',):
        s = tau[1]
        return [(x, tau) for x in (0, 1)] + [(x, s) for x in (0, 1)]
    if tau == (): return [(0, ())]
    return [(tau[0], tau[1:])]

def isexact(tau): return tau[:1] != ('F',)

pats = []
for c in closed:
    if not c.left.startswith('.*'): continue
    pats.append(c)

def settled(ctx, st, sym, right):
    """the configuration: ctx (cells left of the head, nearest last), state st on sym, right part
    type right. True only if some free-left closed pattern surely holds."""
    for c in pats:
        if st not in c.states: continue
        if c.heads is not None and sym not in c.heads: continue
        fixed = c.left[2:]
        if len(fixed) > len(ctx): continue
        Lw = ''.join(map(str, ctx[len(ctx) - len(fixed):])) if fixed else ''
        if fixed and not re.fullmatch(fixed.replace('.', '[01]'), Lw): continue
        if not isexact(right): continue
        R = ''.join(map(str, right))
        if c._half(c.rre, R, False):
            return True
    return False

S = {}      # key -> set of outcomes
C = {}      # key -> max overshoot
deps = {}   # key -> set of keys depending on it
work = []

def get(key, parent):
    if key not in S:
        S[key] = set(); C[key] = None; work.append(key)
    deps.setdefault(key, set()).add(parent)
    return S[key], C[key]

def evaluate(key):
    ctx, tau, q = key
    outs = set(); Cmax = None
    for x, sig in decomps(tau):
        start = (x, q, sig, 0)
        seen = {start}; todo = [start]
        while todo:
            sym, st, right, E = todo.pop()
            Cmax = E if Cmax is None else max(Cmax, E)
            if settled(ctx, st, sym, right):
                outs.add(('S',)); continue
            tr = T[st, sym]
            if tr is None:
                outs.add(('H',)); continue
            b, d, q2 = tr
            if d < 0:
                outs.add(('R', q2, delta(b, right), max(E, 0))); continue
            sub = (tuple((ctx + (b,))[-k:]), right, q2)
            so, sc = get(sub, key)
            if sc is None:
                continue
            base = max(E, 0)
            # the sub-excursion's region has max(|right|, 1) cells counted; a blank right part
            # starts one cell past the parent's end
            over = (max(base, 1) if right == () else base) + sc
            Cmax = max(Cmax, over)
            for o in so:
                if o[0] != 'R':
                    outs.add(o); continue
                _, q3, r2, g = o
                E2 = max(E, over)
                if E2 > EMAX:
                    outs.add(('X',)); continue
                nxt = (b, q3, r2, E2)
                if nxt not in seen:
                    seen.add(nxt); todo.append(nxt)
    return outs, Cmax

roots = set()
def addroot(tau):
    for ctx in itertools.product((0, 1), repeat=k):
        for q in qin:
            key = (ctx, tau, q)
            roots.add(key); get(key, None)
addroot(())
rtypes = {()}
it = 0
while work:
    it += 1
    key = work.pop()
    outs, c = evaluate(key)
    if outs != S[key] or c != C[key]:
        S[key] = outs; C[key] = c
        for p in deps.get(key, ()):
            if p is not None: work.append(p)
    if not work:
        for r in list(roots):
            for o in S[r]:
                if o[0] == 'R' and o[2] not in rtypes:
                    rtypes.add(o[2]); addroot(o[2])
    if it > 2000000: print('gave up'); break

rootC = max(C[r] for r in roots if C[r] is not None)
bad = sorted({o[0] for r in roots for o in S[r] if o[0] == 'X'})
print('%s K=%d k=%d keys=%d roots=%d root types=%d rootC=%d %s' % (m, K, k, len(S), len(roots), len(rtypes), rootC, 'UNBOUNDED' if bad else 'bounded'))
if verbose:
    for r in sorted(roots, key=str)[:40]:
        print(' ', r, C[r], sorted(S[r], key=str)[:6])
