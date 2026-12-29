"""desc_gen.py M EVTC SIDE KL JL KR JR [mono]: the Descent check of desc.py for any (4,2) machine, N from
its evtc patterns (tracked exactly by trie/suffix components), E the frontier (SIDE R, L or LR), and
window components Win(K, J) on each side for the refinement."""
import sys, re
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from desc import *

class Pat:
    """Exact contents while a prefix (in reading order) of one of `exacts`, else ('n', last J cells)."""
    def __init__(self, exacts, J):
        self.pre = set()
        for w in exacts:
            for i in range(len(w) + 1): self.pre.add(tuple(w[:i]))
        self.J = J; self.init = ('e', ())
    def step(self, s, x):
        if s[0] == 'e':
            if s[1] == () and x == 0: return s
            w = s[1] + (x,)
            if w in self.pre: return ('e', w)
            w = (0,) * self.J + w
            return ('n', w[len(w) - self.J:] if self.J else ())
        nr = s[1] + (x,)
        return ('n', nr[len(nr) - self.J:] if self.J else ())

def pnear(s, j):
    if s[0] == 'e':
        w = (0,) * j + s[1]; return w[len(w) - j:]
    nr = s[1]
    if len(nr) >= j: return nr[len(nr) - j:]
    return None
def pexact(s): return s[1] if s[0] == 'e' else None

def load(path):
    pats = []
    for l in open(path):
        l = l.strip()
        if not l: continue
        q = ord(l[0]) - 65
        mm = re.fullmatch(r'(\.\*)?([01]*)\[([01])\]([01]*)(\.\*)?', l[2:])
        lfree, u, x, v, rfree = bool(mm.group(1)), mm.group(2), int(mm.group(3)), mm.group(4), bool(mm.group(5))
        pats.append((q, lfree, tuple(int(c) for c in u), x, tuple(int(c) for c in v), rfree))
    return pats

def strip0(w):  # reading order far -> near; leading blanks dropped
    i = 0
    while i < len(w) and w[i] == 0: i += 1
    return tuple(w[i:])

def build(M, path, side, KL, JL, KR, JR, mono=False):
    pats = load(path)
    # left half in reading order = tape order (far left first); right half in reading order = reversed tape order
    exL = [strip0(u) for (_, lf, u, _, _, _) in pats if not lf]
    exR = [strip0(tuple(reversed(v))) for (_, _, _, _, v, rf) in pats if not rf]
    jl = max([len(u) for (_, lf, u, _, _, _) in pats if lf] + [1])
    jr = max([len(v) for (_, _, _, _, v, rf) in pats if rf] + [1])
    PL = Pat(exL + [()], jl); PR = Pat(exR + [()], jr)
    LA = Auto(Prod(PL, Win(KL, JL))); RA = Auto(Prod(PR, Win(KR, JR)))
    def inN(sL, q, s, sR):
        l, r = sL[0], sR[0]
        for (pq, lf, u, x, v, rf) in pats:
            if pq != q or x != s: continue
            if lf:
                if pnear(l, len(u)) != u: continue
            else:
                if pexact(l) != strip0(u): continue
            vr = tuple(reversed(v))
            if rf:
                if pnear(r, len(v)) != vr: continue
            else:
                if pexact(r) != strip0(vr): continue
            return True
        return False
    def inE(sL, q, s, sR):
        if s != 0: return False
        rb = pexact(sR[0]) == (); lb = pexact(sL[0]) == ()
        return (side in ('R', 'LR') and rb) or (side in ('L', 'LR') and lb)
    return LA, RA, inN, inE

if __name__ == '__main__':
    M, path, side = sys.argv[1:4]; KL, JL, KR, JR = map(int, sys.argv[4:8])
    LA, RA, inN, inE = build(M, path, side, KL, JL, KR, JR)
    check(M, LA, RA, inN, inE, maxshow=int(sys.argv[8]) if len(sys.argv) > 8 else 1)
