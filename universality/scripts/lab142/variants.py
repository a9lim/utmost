# Variants of the (15,2) table with one state's work given to another state.
# Each is run on the paper's layout against the bi-tag step; we report the
# first cycle at which the tape differs, or a stall.
from nw152 import *
import sys
def variant(changes):
    V = dict(T)
    for k, v in changes.items(): V[k] = v
    return V
S = {c: i for i, c in enumerate("ABCDEFGHIJKLMNO")}
def track(V, q, h, prods, word, cycles=6, fuel=400000):
    cells, head, pl = encode(q, h, prods, word)
    prog = cells[:pl]; s = Sim(V, cells, head); w = list(word); done = 0
    while done < cycles:
        halting = (w[0] == ('e', h - 1))
        k = (s.q, s.t.get(s.h, 0))
        if V[k] is None:
            return "halt at cycle %d (%s)" % (done, "expected" if halting else "WRONG")
        if s.steps > fuel:
            return "stall in cycle %d: tail %s" % (done, "".join(".#"[c] for c in s.tape()[-24:]))
        s.step()
        if k == (S['N'], 0):
            s.step(); s.step()
            w = bistep(q, h, prods, w); done += 1
            tape = s.tape(0, s.hi)
            want = dataword(q, h, w)
            got = tape[s.h + 1:]
            while got and got[-1] == 0: got.pop()
            if tape[:pl] != prog: return "program damaged after cycle %d" % done
            if got != want: return "data differs after cycle %d" % done
    return "ok for %d cycles" % done
q, h = 2, 3
prods = [[('one', 1, 0), ('one', 1, 2)], [('one', 0, 0), ('one', 1, 2)]]   # the paper's Example 2.1
word = [('a', 1), ('e', 0), ('a', 0)]
tests = {
 "unchanged": {},
 "O := K  (N/b -> cRK)": {(S['N'], 1): (0, 'R', S['K'])},
 "F := E  (D/c -> cLE)": {(S['D'], 0): (0, 'L', S['E'])},
 "K := O  (K/c -> cRN)": {(S['K'], 0): (0, 'R', S['N'])},
 "L := A  (K/c -> cRA)": {(S['K'], 0): (0, 'R', S['A'])},
 "J := H  (I/b -> bLH)": {(S['I'], 1): (1, 'L', S['H'])},
}
for name, ch in tests.items():
    print("%-24s %s" % (name, track(variant(ch), q, h, prods, word)))
