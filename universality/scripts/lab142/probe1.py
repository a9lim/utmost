# Probe 1: the unchanged (15,2) table on data with ONE-cell separators.
# Claim: a cycle counts the first run of units, and the restore erases that
# symbol AND the next one (deletion number 2): a 2-tag step.
from nw152 import *
def run_cycle(cells, head, fuel=10**6):
    s = Sim(T, cells, head)
    for _ in range(fuel):
        k = (s.q, s.t.get(s.h, 0))
        if T[k] is None: return s, "halt"
        s.step()
        if k == (13, 0):            # N on c: end of the restore
            s.step(); s.step()
            return s, "cycle"
    return s, "fuel"
q, h = 2, 2
prods = [[('one', 1, 0), ('one', 0, 0)]]   # P(e1,a1)=a2 e1, P(e1,a2)=a1 e1
prog = program(q, h, prods)
def sym(n, sep): return rep([C, B], n) + [B] * sep
for seps in ([1, 1, 1, 1], [2, 2, 2, 2], [1, 2, 1, 2], [3, 1, 2, 2]):
    ns = [3, 11, 3, 11]
    data = sum((sym(n, sp) for n, sp in zip(ns, seps)), [])
    cells = prog + [B, C] + data
    s, why = run_cycle(cells, len(prog) + 1)
    tape = s.tape(0, s.hi)
    rest = tape[s.h + 1:]
    while rest and rest[-1] == 0: rest.pop()
    print("seps", seps, why, "program intact", tape[:len(prog)] == prog,
          "left of head", "".join(".#"[c] for c in tape[len(prog):s.h + 1])[-12:],
          "\n   data now", "".join(".#"[c] for c in rest))
