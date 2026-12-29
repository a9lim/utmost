#!/usr/bin/env python3
"""complete.py SPEC FILE K P BLOCK...: close a pattern union under the sampled check of pcheck.py
by adding, for each instance that leaves it, the generalized pattern of its successor (bpat.py's
gen with K, P); repeat until nothing leaves. Stops at an instance that halts. Rewrites FILE."""
import os, sys, importlib.util, re, itertools
here = os.path.dirname(os.path.abspath(__file__)) + '/'
def load(name):
    spec = importlib.util.spec_from_file_location(name, here + name + '.py')
    m = importlib.util.module_from_spec(spec)
    src = open(here + name + '.py').read().replace('\nmain()', '\n')
    exec(compile(src, name, 'exec'), m.__dict__)
    return m
pc = load('pcheck'); bp = load('bpat')
spec, f, K, P = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
blocks = sys.argv[5:]
T = pc.parse(spec)
pats = [l.strip() for l in open(f) if l.strip() and not l.startswith('#')]
have = set(pats)
for it in range(200):
    cp = [pc.compile_pat(p) for p in pats]
    added = []
    for p in pats:
        q, L, h, R = pc.split(p)
        for qq in q:
            for l in pc.expand(L, None):
                for r in pc.expand(R, None):
                    a = T[(ord(qq) - 65, h)]
                    if a is None:
                        sys.exit('HALT %s %s:%s[%d]%s' % (p, qq, l, h, r))
                    w, d, nq = a
                    cells = list(l) + [str(w)] + list(r)
                    hp = len(l) + d
                    if hp < 0: cells.insert(0, '0'); hp = 0
                    if hp >= len(cells): cells.append('0')
                    nl = ''.join(cells[:hp]).lstrip('0'); nh = int(cells[hp]); nr = ''.join(cells[hp + 1:]).rstrip('0')
                    if not pc.member(cp, 'ABCD'[nq], nl, nh, nr):
                        np_ = '%s:%s[%d]%s' % ('ABCD'[nq], bp.gen(nl, blocks, K, P), nh, bp.gen(nr, blocks, K, P))
                        if np_ not in have:
                            have.add(np_); added.append(np_)
    print('round', it, 'added', len(added), 'total', len(pats) + len(added))
    if not added: break
    pats += added
open(f, 'w').write('\n'.join(pats) + '\n')
