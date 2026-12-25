# Which table entries does a run of Example 2.1 use? (15,2), (9,3), (5,5).
import nw152, nw93, nw55
q, h = 2, 3
prods = [[('two', 0, 1, 0), ('one', 1, 2)], [('one', 0, 0), ('two', 1, 0, 1)]]
word = [('a', 1), ('e', 0), ('a', 0), ('a', 1), ('e', 1), ('a', 1)]
def count(T, cells, head, steps):
    s = nw152.Sim(T, cells, head); used = set()
    while s.steps < steps:
        k = (s.q, s.t.get(s.h, 0))
        if T[k] is None: used.add(k); break
        used.add(k); s.step()
    instr = sum(1 for k in T if T[k] is not None)
    return "%d of %d instructions used in %d steps%s" % (len([k for k in used if T[k] is not None]), instr, s.steps,
        "; halted" if T[(s.q, s.t.get(s.h, 0))] is None else "")
c, hd, _ = nw152.encode(q, h, prods, word); print("(15,2)", count(nw152.T, c, hd, 3000000))
c = nw93.program(q, h, prods); pl = len(c); c += nw93.dataword(q, h, word); print("(9,3) ", count(nw93.T, c, pl, 3000000))
c, hd, _ = nw55.encode(q, h, prods, word); print("(5,5) ", count(nw55.T, c, hd, 3000000))
