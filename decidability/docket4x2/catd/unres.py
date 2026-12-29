"""unresolved visits on tail words of n cells: run 2,000,000 steps and report how the tape and the head go"""
import os, sys, itertools
from vp import *
DFA = {}
for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'dfas.tsv')):
    f = l.rstrip('\n').split('\t'); DFA[(f[0], f[1])] = eval(f[4])
spec, side, n = sys.argv[1], sys.argv[2], int(sys.argv[3])
dfa, R = DFA[(spec, side)]
T, m, lent = mach(spec, side)
def cls(w):
    l = 0
    for x in reversed(w): l = dfa[l][x]
    return l
shown = 0
for u in itertools.product((0, 1), repeat=n):
    if u[-1] == 0 or cls(u) not in R: continue
    for q in lent:
        r = visit(T, q, u, steps=50000)
        if r[0] != '?': continue
        tape = list(u) + [0] * 10; pos = 0; st = q; mx = 0; marks = []
        for i in range(2000000):
            if pos >= len(tape) - 1: tape += [0] * 1000
            a = T[(st, tape[pos])]
            if a is None: marks.append(('H', i)); break
            tape[pos] = a[0]; pos += 1 if a[1] == 'L' else -1; st = a[2]
            if pos < 0: marks.append(('ret', i)); break
            if pos > mx: mx = pos
            if i in (50000, 200000, 1000000): marks.append((i, mx, pos))
        print(S[q], w2s(u), marks, 'deepest', mx, 'end', w2s(norm(tape))[-30:] if len(norm(tape)) < 3000 else '...')
        shown += 1
        if shown >= 4: sys.exit()
