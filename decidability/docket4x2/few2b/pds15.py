# Pushdown abstraction of a TM: left half-tape exact (stack, top = nearest cell, bottom ⊥ = blanks),
# right half-tape abstracted to a window of W nearest cells (farther cells adversarial).
# post* by Schwoon's saturation. Control p = ((q*2+s) << W) | win, win bit i = cell i to the right (0 = nearest).
import sys
from collections import defaultdict
BOT = 2; EPS = -1

def parse(spec):
    T = {}
    for q, part in enumerate(spec.split('_')):
        for s in range(2):
            t = part[3*s:3*s+3]
            T[(q, s)] = None if t[0] == '-' else (int(t[0]), t[1], ord(t[2]) - 65)
    return T

class PDS:
    def __init__(self, spec, W):
        self.T = parse(spec); self.W = W; self.mask = (1 << W) - 1
        self.rules = {}
    def ctl(self, q, s, win): return ((q*2+s) << self.W) | win
    def dec(self, p): return (p >> self.W) // 2, (p >> self.W) % 2, p & self.mask
    def rules_for(self, p, g):
        key = (p, g)
        if key in self.rules: return self.rules[key]
        q, s, win = self.dec(p); W = self.W
        t = self.T[(q, s)]; out = []
        if t is not None:
            w, d, q2 = t
            if d == 'R':
                r0 = win & 1
                for c in (0, 1):
                    p2 = self.ctl(q2, r0, (win >> 1) | (c << (W-1)))
                    if g == BOT and w == 0: out.append((p2, (BOT,)))
                    else: out.append((p2, (w, g)))
            else:
                nw = ((win << 1) | w) & self.mask
                if g == BOT: out.append((self.ctl(q2, 0, nw), (BOT,)))
                else: out.append((self.ctl(q2, g, nw), ()))
        self.rules[key] = out
        return out

def poststar(pds, starts):
    # starts: list of (p, stackword tuple top-first ending in BOT). Build initial automaton.
    F = 'f'; nid = [0]
    rel_from = defaultdict(set)   # state -> set of (g, q)
    eps_into = defaultdict(set)   # q -> set of p with (p, EPS, q) in rel
    rel = set()
    trans = []
    mids = {}
    for (p, w) in starts:
        cur = p
        for i, g in enumerate(w):
            nxt = F if i == len(w) - 1 else ('i', p, i, w)
            if i == 0: trans.append((cur, g, nxt))
            else:
                if (cur, g, nxt) not in rel:
                    rel.add((cur, g, nxt)); rel_from[cur].add((g, nxt))
            cur = nxt
    def add_rel(t):
        if t in rel: return False
        rel.add(t); a, g, b = t
        if g == EPS: eps_into[b].add(a)
        else: rel_from[a].add((g, b))
        return True
    while trans:
        t = trans.pop()
        if t in rel: continue
        add_rel(t)
        p, g, q = t
        if g != EPS:
            for (p2, w) in pds.rules_for(p, g):
                if len(w) == 0: trans.append((p2, EPS, q))
                elif len(w) == 1: trans.append((p2, w[0], q))
                else:
                    m = mids.get((p2, w[0]))
                    if m is None: m = ('m', p2, w[0]); mids[(p2, w[0])] = m
                    trans.append((p2, w[0], m))
                    if add_rel((m, w[1], q)):
                        for p3 in list(eps_into[m]): trans.append((p3, w[1], q))
        else:
            for (g2, q2) in list(rel_from[q]): trans.append((p, g2, q2))
    return rel, rel_from, eps_into, F

def accepts_bot(rel_from, eps_into, p, F):
    # does p accept the stack "⊥"? p -⊥-> F (eps already folded into rel_from for control states)
    return (BOT, F) in rel_from[p]

if __name__ == '__main__':
    spec = '---0LB_0LC1LC_1RD0LA_1RC0RD'
    W = int(sys.argv[1]); pre = sys.argv[2]  # right side prefix after head, e.g. 100100100100
    pds = PDS(spec, W)
    C, D = 2, 3
    # successor of frontier: C reading 0 -> 1 R D. right side = pre (+ adversarial). new head = pre[0], window = pre[1:] + adv
    starts = []
    rest = pre[1:]
    import itertools
    free = W - len(rest)
    if free < 0: rest = rest[:W]; free = 0
    for bits in itertools.product((0, 1), repeat=free):
        cells = [int(c) for c in rest] + list(bits)
        win = sum(b << i for i, b in enumerate(cells))
        starts.append((pds.ctl(D, int(pre[0]), win), (1, BOT)))
    rel, rel_from, eps_into, F = poststar(pds, starts)
    ctls = set(t[0] for t in rel if not isinstance(t[0], tuple) and t[0] != F)
    print('W', W, 'rel', len(rel), 'controls', len(ctls))
    bad = []
    for p in ctls:
        q, s, win = pds.dec(p)
        if q == C and s == 0 and (win & 7) == 1 and accepts_bot(rel_from, eps_into, p, F):
            bad.append(win)
    print('frontier configs reachable:', len(bad), [format(b, '0%db' % W)[::-1] for b in bad[:10]])
