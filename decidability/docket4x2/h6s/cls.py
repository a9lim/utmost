"""Classes closed under append0 (D none), merge, turn, end1.turn; reduced (inert prefix stripped)."""
import sys, collections, re
import gm
def red(U):
    U = tuple(U); i = 0
    while True:
        if i < len(U) and U[i] == 0: i += 1
        elif i + 1 < len(U) and U[i] == 1 and U[i+1] == 1: i += 2
        else: return U[i:]
def nm(q):
    if q in ('H', 'I'): return q
    return (red(q[0]), q[1])
def callee(q):
    U, D = q
    return gm.F(U + ((D if D is not None else 0),))
def turn(q):
    X = callee(q); return nm(gm.one1(X, 1))
def merge(q):
    X = callee(q); return nm(gm.one1(X, 2))
def end1turn(q):
    t = turn(q)
    return t if t == 'H' else nm(gm.one1(t, 1))
def app0(q):
    return nm((q[0] + (0,), None)) if q[1] is None else None
def s(q):
    if q in ('H','I'): return q
    w = ''.join(map(str, q[0])) if q[0] else 'e'
    return w + ('|' + str(q[1]) if q[1] else '')
ZMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 3
start = ((), None)
seen = {start}; todo = [start]; T = {}
while todo:
    q = todo.pop()
    row = {'a0': app0(q), 'mg': merge(q), 'tn': turn(q), 'e1': end1turn(q)}
    T[q] = row
    for k, r in row.items():
        if r is None or r in ('H', 'I'): continue
        if r not in seen and r[0].count(0) <= ZMAX: seen.add(r); todo.append(r)
live = lambda q: callee(q) not in ('H',)
for q in sorted(seen, key=lambda q: (len(q[0]), q[0], str(q[1]))):
    r = T[q]
    print('%-10s %-5s callee=%-14s a0=%-8s mg=%-8s tn=%-8s e1=%-8s' % (s(q), 'live' if live(q) else 'dead',
          s(nm(callee(q))), s(r['a0']) if r['a0'] else '-', s(r['mg']), s(r['tn']), s(r['e1'])))
print(len(seen))
