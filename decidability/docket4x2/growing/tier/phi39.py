#!/usr/bin/env python3
"""phi39.py: #39's visit map on the free word W of B:[0]010 W, in closed form, checked against
simulation (vcheck.run) on every W of up to N cells.

    Phi(t_1 .. t_n 1 x R) = halt (x = 1) | 0 (1 0^(a_1+1)) .. (1 0^(a_n+1)) 0 1 R (x = 0),
    t_i = 0 1^a_i 0; closed if the parse runs off the end of W."""
import sys, os
from itertools import product
from vcheck import M, run, start, fmap, HERE

def phi(W):
    p = 0; out = '0'
    while True:
        if p >= len(W) or '1' not in W[p:]:
            return 'C', None
        if W[p] == '1':
            x = W[p+1] if p+1 < len(W) else '0'
            if x == '1': return 'H', None
            return 'V', (out + '01' + W[p+2:]).rstrip('0')
        # token 0 1^a 0
        q = p + 1
        while q < len(W) and W[q] == '1': q += 1
        a = q - p - 1
        out += '1' + '0' * (a + 1)
        p = q + 1

if __name__ == '__main__':
    N = int(sys.argv[1])
    m, pat_s, u, wt = M['39']
    tm = fmap.parse(m); pat = fmap.Pat(pat_s)
    closed = [fmap.Pat(l.strip()) for l in open(os.path.join(HERE, m + '.closed')) if l.strip()]
    bad = 0
    for n in range(N + 1):
        for ws in product('01', repeat=n):
            W = ''.join(ws)
            tape, pos = start(pat, W)
            e, vis = run(tm, pat, closed, 1, tape, pos, 200000)
            # simulate first transition only
            r, W2 = phi(W.rstrip('0'))
            if len(vis) >= 2:
                sim = ('V', vis[1][4:])
            else:
                sim = (e, None)
            if (r, W2) != sim:
                bad += 1
                if bad < 10: print('mismatch', W, (r, W2), sim)
    print('checked to', N, 'mismatches', bad)
