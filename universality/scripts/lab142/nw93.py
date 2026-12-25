# Neary and Woods's U(9,3): table, encoder (copied from src/universal/neary_woods.rs), trace at turns.
import sys
from nw152 import parse, Sim, bistep
SPEC = "1RA0LB2RC_0LC0LB2LB_0LC1LD2RA_1LI1LD2LD_0RF---2LH_1LD1RF2RF_2LD1RG2RG_0RG0RI2RH_1LE0RH0RA"
def parse3(spec):
    T = {}
    for q, row in enumerate(spec.split("_")):
        for s in range(3):
            e = row[3*s:3*s+3]
            T[(q, s)] = None if e == "---" else (int(e[0]), e[1], ord(e[2]) - 65)
    return T
T = parse3(SPEC)
C, B, DL = 0, 1, 2
def rep(w, n): return list(w) * n
def enc_a(i): return rep([B], 4*i - 1)
def enc_e(j, q, h): return rep([B], 4*j*q)
V = [DL, C, C]
def prod_a(i): return [DL, DL, C, C, DL] + rep([C], 8*i)
def prod_e(p, q, h):
    m = p[-1] + 1
    if p[0] == 'one':
        return [DL, C, C, DL, DL] + rep([C], 8*m*q + 2) + [DL] + rep([C], 8*(p[1] + 1))
    return [DL, DL] + rep([C], 8*m*q + 2) + [DL] + rep([C], 8*(p[2] + 1)) + [DL] + rep([C], 8*(p[1] + 1))
def program(q, h, prods):
    out = [B, C, C, B, C]; first = True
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
def show(s):
    out = ""
    for i in range(s.lo, s.hi + 1):
        ch = ".#|"[s.t.get(i, 0)]
        out += ("[" + ch + "]") if i == s.h else ch
    return "%6d %s %s" % (s.steps, "ABCDEFGHI"[s.q], out)
if __name__ == "__main__":
    q, h = 1, 2
    prods = [[('two', 0, 0, 1)]] if len(sys.argv) > 3 else [[('one', 0, 1)]]
    word = [('a', 0), ('e', 0), ('a', 0), ('a', 0)]
    cells = program(q, h, prods); pl = len(cells); cells += dataword(q, h, word)
    s = Sim(T, cells, pl)
    N = int(sys.argv[1]); lo = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    last = None; n = 0; print(show(s))
    while True:
        a = T[(s.q, s.t.get(s.h, 0))]
        if a is None: print("HALT", show(s)); break
        if a[1] != last and last is not None:
            n += 1
            if n >= lo: print(show(s))
            if n >= N: break
        last = a[1]; s.step()
