# print the tape at every change of direction
from nw152 import *
import sys
q, h = 1, 2
prods = [[('one', 0, 1)]]
word = [('a', 0), ('e', 0), ('a', 0)]
cells, head, pl = encode(q, h, prods, word)
s = Sim(T, cells, head)
N = int(sys.argv[1]); lo = int(sys.argv[2]) if len(sys.argv) > 2 else 0
lastdir = None; n = 0
print(s.show())
while True:
    k = (s.q, s.t.get(s.h, 0)); a = T[k]
    if a is None: print("HALT", s.show()); break
    if a[1] != lastdir and lastdir is not None:
        n += 1
        if n >= lo: print(s.show())
        if n >= N: break
    lastdir = a[1]
    s.step()
