"""Probe: for every cyclic program of length N with P pushes, every
periodic pattern rho of the given kind, and start lengths n0 in
[base, base + R), does trunc(S_rho, n0) follow rho for J periods
(grow/balanced), or all the way down to a short queue (drain)?
Exact up to the probe's horizon (J periods), not a proof of for ever."""
import sys
from itertools import product
from rigid import analyse, reduce_frac, series, pdeg

def canon(s):
    return min(s[i:] + s[:i] for i in range(len(s)))

def probe(prog, rho, R=400, J=600):
    num, den, Us, offs, g = analyse(prog, rho)
    Ls = [reduce_frac(un, ud) for un, ud in Us]
    pre = max(pdeg(un) for un, _ in Ls) + 2
    if g < 0:
        base = pre + 8 + J * (-g)
    else:
        base = pre + 8
    top = base + R + J * max(g, 0) + 64
    coefs = [series(un, ud, top) for un, ud in Ls]
    good = []
    for r in range(R):
        n0 = base + r; ok = True
        for jj in range(J):
            for i in range(len(rho)):
                ln = n0 + jj * g + offs[i]
                if ln <= pre:
                    break
                if coefs[i][ln - 1] != rho[i]:
                    ok = False; break
            if not ok or n0 + jj * g <= pre:
                break
        if ok:
            good.append(n0)
    return g, good

if __name__ == '__main__':
    N = int(sys.argv[1]); P = int(sys.argv[2]); kind = sys.argv[3]
    D = N - P
    seen = set(); hits = 0; tested = 0
    for m in range(1 << N):
        if bin(m).count('1') != D: continue
        s = ''.join('D' if (m >> i) & 1 else 'P' for i in range(N))
        c = canon(s)
        if c in seen: continue
        seen.add(c)
        prog = [0 if ch == 'P' else 1 for ch in c]
        for rho in product((0, 1), repeat=P):
            g = 2 * P - sum(rho) - D
            if (kind == 'grow' and g <= 0) or (kind == 'drain' and g >= 0) or (kind == 'bal' and g != 0):
                continue
            tested += 1
            g, good = probe(prog, list(rho), R=int(sys.argv[4]) if len(sys.argv) > 4 else 200,
                            J=int(sys.argv[5]) if len(sys.argv) > 5 else 300)
            if good:
                hits += 1
                print(c, ''.join(map(str, rho)), 'g', g, 'persisting starts', len(good), good[:5])
    print('classes', len(seen), 'patterns tested', tested, 'persisting', hits)
