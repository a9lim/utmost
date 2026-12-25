# Neary and Woods's U(5,5): table and encoder (copied from src/universal/neary_woods.rs), traces.
import sys
from nw152 import Sim, bistep
SPEC = "2LA3LA0RB1LA1LA_1LC3RB0RB3RA3RB_2LC4RE2RC1LC1LE_2LC3RD0RD---1LB_---4RC4RA---1LD"
def parse5(spec, n=5):
    T = {}
    for q, row in enumerate(spec.split("_")):
        for s in range(n):
            e = row[3*s:3*s+3]
            T[(q, s)] = None if e == "---" else (int(e[0]), e[1], ord(e[2]) - 65)
    return T
T = parse5(SPEC)
C, B, DL, G, D = 0, 1, 2, 3, 4
CH = ".#|gd"
def rep(w, n): return list(w) * n
def enc_a(i): return rep([B], 4*i - 1)
def enc_e(j, q, h):
    if j == h: return rep([B], 4*h*q + 3) + [DL]
    return rep([B], 4*j*q)
V = [DL]
def prod_a(i): return [DL, DL] + rep([D], 16*i - 6)
def prod_e(p, q, h):
    m = p[-1] + 1; halt = (m == h)
    n = 16*h*q + 14 if halt else 16*m*q
    if p[0] == 'one':
        return [DL, DL] + rep([D], n) + [DL] + rep([D], 16*(p[1] + 1) - 6)
    return [DL] + rep([D], n) + [DL] + rep([D], 16*(p[2] + 1) - 2) + [DL] + rep([D], 16*(p[1] + 1) - 6)
def program(q, h, prods):
    out = [C, D, DL]; first = True
    for j in range(h - 2, -1, -1):
        for i in range(q - 1, -1, -1):
            if not first: out += V
            first = False
            out += prod_e(prods[j][i], q, h)
    for i in range(q, 0, -1): out += V*2 + prod_a(i)
    return out + V*3
def dataword(q, h, word):
    out = []
    for s in word:
        if s[0] == 'a': out += enc_a(s[1] + 1) + [DL]
        else: out += enc_e(s[1] + 1, q, h)
    return out
def encode(q, h, prods, word):
    cells = program(q, h, prods); pl = len(cells)
    return cells + dataword(q, h, word), pl, pl
def show(s, W=None):
    lo, hi = (s.lo, s.hi + 1) if W is None else (s.h - W, s.h + W)
    out = ""
    for i in range(lo, hi):
        ch = CH[s.t.get(i, 0)]
        out += ("[" + ch + "]") if i == s.h else ch
    return "%6d %s %s" % (s.steps, "ABCDE"[s.q], out)
if __name__ == "__main__":
    q, h = 1, 2
    prods = [[('one', 0, 1)]]
    word = [('a', 0), ('e', 0), ('a', 0), ('a', 0)]
    cells, head, pl = encode(q, h, prods, word)
    s = Sim(T, cells, head)
    mode = sys.argv[1]
    if mode == "turns":
        N = int(sys.argv[2]); last = None; n = 0; print(show(s))
        while True:
            a = T[(s.q, s.t.get(s.h, 0))]
            if a is None: print("HALT", show(s)); break
            if a[1] != last and last is not None:
                n += 1; print(show(s))
                if n >= N: break
            last = a[1]; s.step()
    else:
        a, b = int(sys.argv[2]), int(sys.argv[3])
        while s.steps < b:
            if s.steps >= a: print(show(s, 24))
            if not s.step(): print("HALT"); break
