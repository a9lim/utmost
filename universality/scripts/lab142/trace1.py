from nw152 import *
q, h = 1, 2
prods = [[('one', 0, 1)]]
word = [('a', 0), ('e', 0), ('a', 0)]
cells, head, pl = encode(q, h, prods, word)
print("program", "".join(".#"[c] for c in cells[:pl]), "len", pl, "total", len(cells))
s = Sim(T, cells, head)
import sys
N = int(sys.argv[1]) if len(sys.argv) > 1 else 400
lastdir = None
print(s.show())
for _ in range(N):
    k = (s.q, s.t.get(s.h, 0)); a = T[k]
    if a is None: print("HALT", s.show()); break
    d = a[1]
    s.step()
    if d != lastdir or True:
        print(s.show())
    lastdir = d
