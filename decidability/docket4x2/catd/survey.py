"""per side: over every tail word of n cells (tail DFA), n = 8, 10, 12: the most growth of a whole visit,
the most growth before a later sub-visit, the longest crossing sequence, visits unresolved in 50,000 steps"""
import os, sys, itertools, collections
from multiprocessing import Pool
from vp import *
DFA = {}
for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'dfas.tsv')):
    f = l.rstrip('\n').split('\t'); DFA[(f[0], f[1])] = eval(f[4])
def stats(T, q0, u, steps=50000):
    tape = list(u) + [0] * 64; pos = 0; q = q0; down = collections.Counter(); sv = []; cur = None
    for i in range(steps):
        if pos >= len(tape) - 2: tape += [0] * 64
        if pos >= len(u) and all(x == 0 for x in tape[pos:]) and left_forever(T, q): return 'E', None, None, None
        a = T[(q, tape[pos])]
        if a is None: return 'H', None, max(down.values(), default=0), sv
        tape[pos] = a[0]
        npos = pos + (1 if a[1] == 'L' else -1)
        if npos > pos: down[pos] += 1
        if pos == 0 and npos == 1: cur = len(norm(tape[1:]))
        if pos == 1 and npos == 0: sv.append(cur)
        pos = npos; q = a[2]
        if pos < 0: return q, len(norm(tape)), max([v for p, v in down.items() if p >= 1], default=0), sv
    return '?', None, None, None
def one(row):
    spec, side = row
    dfa, R = DFA[row]; R = set(R)
    T, m, lent = mach(spec, side)
    def cls(w):
        l = 0
        for x in reversed(w): l = dfa[l][x]
        return l
    out = []
    for n in (8, 10, 12):
        g = gl = cs = un = 0
        for u in itertools.product((0, 1), repeat=n):
            if u[-1] == 0 or cls(u) not in R: continue
            for q in lent:
                r, L, c, sv = stats(T, q, u)
                if r == '?': un += 1; continue
                if isinstance(r, int): g = max(g, L - n)
                if c is not None: cs = max(cs, c)
                if sv:
                    for k, s in enumerate(sv):
                        if k: gl = max(gl, s - (n - 1))
        out.append('%d/%d/%d/%d' % (g, gl, cs, un))
    return '%s\t%s\t%s' % (spec, side, '\t'.join(out))
if __name__ == '__main__':
    rows = [tuple(l.split()[:2]) for l in open(sys.argv[1]) if tuple(l.split()[:2]) in DFA]
    with Pool(int(sys.argv[2])) as p:
        for r in p.imap_unordered(one, rows): print(r, flush=True)
