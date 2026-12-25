# (5,5) with the symbol g identified with another symbol: does one cycle still come out?
from nw55 import *
def ident(g_as):
    V = {}
    for (q, s), a in T.items():
        if s == G: continue
        V[(q, s)] = None if a is None else ((g_as if a[0] == G else a[0]), a[1], a[2])
    for q in range(5): V[(q, G)] = None
    return V
def run(V, q, h, prods, word, fuel=200000):
    cells, head, pl = encode(q, h, prods, word)
    s = Sim(V, cells, head); want = bistep(q, h, prods, list(word))
    while s.steps < fuel:
        k = (s.q, s.t.get(s.h, 0))
        if V[k] is None: return "stops at %s/%s after %d steps" % ("ABCDE"[k[0]], CH[k[1]], s.steps)
        s.step()
        if k == (4, DL):
            got = s.tape(s.h, s.hi)
            while got and got[-1] == 0: got.pop()
            return "cycle ends; data %s" % ("right" if got == dataword(q, h, want) else "WRONG: " + "".join(CH[c] for c in got[:40]))
    return "no cycle in %d steps; head at %d of [%d, %d]" % (fuel, s.h, s.lo, s.hi)
q, h = 2, 3
prods = [[('one', 1, 0), ('one', 1, 2)], [('one', 0, 0), ('one', 1, 2)]]
word = [('a', 1), ('e', 0), ('a', 0)]
print("unchanged   ", run(T, q, h, prods, word))
for name, sym in (("g := b", B), ("g := d", D), ("g := c", C), ("g := delta", DL)):
    print("%-12s" % name, run(ident(sym), q, h, prods, word))
