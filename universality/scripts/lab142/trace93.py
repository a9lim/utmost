from nw93 import *
import sys
q, h = 1, 2
prods = [[('one', 0, 1)]]
word = [('a', 0), ('e', 0), ('a', 0), ('a', 0)]
cells = program(q, h, prods); pl = len(cells); cells += dataword(q, h, word)
s = Sim(T, cells, pl)
a, b = int(sys.argv[1]), int(sys.argv[2])
W = 26
while s.steps < b:
    if s.steps >= a:
        lo, hi = s.h - W, s.h + W
        row = "".join(("[" + ".#|"[s.t.get(i, 0)] + "]") if i == s.h else ".#|"[s.t.get(i, 0)] for i in range(lo, hi))
        print("%5d %s %s" % (s.steps, "ABCDEFGHI"[s.q], row))
    if not s.step(): print("HALT"); break
