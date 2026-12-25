# Neary and Woods's U(15,2): table, encoder (a copy of src/universal/neary_woods.rs
# for Nw::U15x2), a stepper, and a trace printer.
import sys
SPEC = "0RB1RA_1RC1RA_0LG0LE_0LF1LE_1RA1LD_1LD1LD_0LH1LG_1LI1LG_0RA1LJ_1LK---_0RL1RN_0RM1RL_0LB1RL_0LC0RO_0RN1RN"
def parse(spec):
    T = {}
    for q, row in enumerate(spec.split("_")):
        for s in range(2):
            e = row[3*s:3*s+3]
            T[(q, s)] = None if e == "---" else (int(e[0]), e[1], ord(e[2]) - 65)
    return T
T = parse(SPEC)
C, B = 0, 1
def rep(w, n): return list(w) * n
# productions: ('one', k, m) or ('two', v, k, m), 0-based; system (q, h, prods[j][i])
def enc_a(i): return rep([C, B], 8*i - 5)
def enc_e(j, q, h):
    if j == h: return rep([C, B], 8*h*q + 3) + [B, B]
    return rep([C, B], 8*j*q)
SEP = [B, B]; V = [C, B]
def prod_a(i): return rep([C, B], 4) + rep([C, C, C, B], 2) + rep([C, C], 8*i - 5)
def prod_e(p, q, h):
    m = p[-1] + 1; halt = (m == h); out = []
    if p[0] == 'one':
        k = p[1] + 1
        if halt: out += rep([C, B], 3) + rep([C, C, C, B], 2) + rep([C, C], 8*h*q + 3)
        else: out += rep([C, B], 5) + rep([C, C], 8*m*q)
        out += rep([C, C, C, B], 2) + rep([C, C], 8*k - 5)
    else:
        v, k = p[1] + 1, p[2] + 1
        if halt: out += rep([C, B], 1) + rep([C, C, C, B], 2) + rep([C, C], 8*h*q + 3)
        else: out += rep([C, B], 3) + rep([C, C], 8*m*q)
        out += rep([C, C, C, B], 2) + rep([C, C], 8*k - 5)
        out += rep([C, C, C, B], 2) + rep([C, C], 8*v - 5)
    return out
def a_block(q):
    out = []
    for i in range(q, 0, -1): out += V*2 + prod_a(i)
    return out + V*3
def program(q, h, prods):
    out = [B, B, C, C, C, B]; first = True
    for j in range(h - 2, -1, -1):
        for i in range(q - 1, -1, -1):
            if not first: out += V
            first = False
            out += prod_e(prods[j][i], q, h)
    return out + a_block(q)
def dataword(q, h, word):
    out = []
    for s in word:
        if s[0] == 'a': out += enc_a(s[1] + 1) + SEP
        else: out += enc_e(s[1] + 1, q, h)
    return out
def encode(q, h, prods, word):
    cells = program(q, h, prods); pl = len(cells)
    cells += [B, C]; head = len(cells) - 1
    return cells + dataword(q, h, word), head, pl
def bistep(q, h, prods, w):
    s = w[0]
    if s[0] == 'a': return w[1:] + [s]
    if s[1] == h - 1: return None
    p = prods[s[1]][w[1][1]]
    if p[0] == 'one': return w[2:] + [('a', p[1]), ('e', p[2])]
    return w[2:] + [('a', p[1]), ('a', p[2]), ('e', p[3])]
class Sim:
    def __init__(self, T, cells, head, state=0):
        self.T = T; self.t = dict((i, c) for i, c in enumerate(cells) if c); self.h = head; self.q = state
        self.steps = 0; self.lo = 0; self.hi = len(cells) - 1; self.uses = {}
    def step(self):
        k = (self.q, self.t.get(self.h, 0)); a = self.T[k]
        if a is None: return False
        self.uses[k] = self.uses.get(k, 0) + 1
        if a[0]: self.t[self.h] = a[0]
        else: self.t.pop(self.h, None)
        self.h += 1 if a[1] == 'R' else -1; self.q = a[2]; self.steps += 1
        self.lo = min(self.lo, self.h); self.hi = max(self.hi, self.h)
        return True
    def tape(self, lo=None, hi=None):
        lo = self.lo if lo is None else lo; hi = self.hi if hi is None else hi
        return [self.t.get(i, 0) for i in range(lo, hi + 1)]
    def show(self):
        s = ""
        for i in range(self.lo, self.hi + 1):
            ch = ".#"[self.t.get(i, 0)]
            s += ("[" + ch + "]") if i == self.h else ch
        return "%6d %s %s" % (self.steps, "ABCDEFGHIJKLMNO"[self.q], s)
