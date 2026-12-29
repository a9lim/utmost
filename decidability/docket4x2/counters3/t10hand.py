"""T10: the hand counter level (counters3 notes §0) built as an explicit level over the lifted
certificate, and the live transitions it fails on."""
import os, sys
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cpipe, t10
import lplevels as LPL
import numpy as np
wl, wr = map(int, sys.argv[1:3])
SP = '/private/tmp/claude-501/s/108434598446/scratchpad/c3/'
c = LPL.Cert(open(SP + 't10.part.%d.%d' % (wl, wr)).read().strip())
coarse = LPL.Cert(open(SP + 't10.base.part').read().strip())
c.levels = cpipe.lift(c, coarse, coarse.levels)
trans, live = cpipe.live_of(c)
need = {t for t in trans if not cpipe.sweep_ok(c, t)}
c.wl, c.wr = cpipe.words(c.kl, c.dl), cpipe.words(c.kr, c.dr)
piL = [cpipe.follow(t10.DL, w) for w in c.wl]; piR = [cpipe.follow(t10.DR, w) for w in c.wr]
FL = cpipe.mapped(c.kl, c.dl, piL, t10.lrules, set()); FR = cpipe.mapped(c.kr, c.dr, piR, t10.rrules, set())
ML = FL.matrices(); MR = FR.matrices()
IL = {nm: i for i, nm in enumerate(FL.names)}; IR = {nm: i for i, nm in enumerate(FR.names)}
dl, dr = len(FL.names), len(FR.names)
ZS = {t10.Z1S, t10.Z1FC, t10.Z0C, t10.Z1FD, t10.Z0D, t10.BL}
def last(w, k):  # last k cells of a word (reading order: last = nearest the head)
    return tuple(w[-k:]) if len(w) >= k else tuple([0] * (k - len(w)) + w)
def V(sig, s, b):
    """V_sig(s . R) as {right coord: coef}; b the right state of R."""
    seen = piR[b] == 1
    if sig == 'Z':
        return {IR['VZ']: 1} if s else {IR['VD']: 1}
    if sig == 'D':
        out = {IR['VE']: 2}
        if s == 0 and seen: out[0] = 1
        return out
    return {} if s else {IR['VZ']: 1}
def build():
    W = np.zeros((c.ncls, dl, dr), dtype=object)
    for cl in range(c.ncls):
        a, q, s, b = c.decode(cl)
        if c.T[(q, s)] is None: continue
        pa = piL[a]
        lastl = last(c.wl[a], 1)[0]
        nextr = last(c.wr[b], 1)[0]   # the cell right of the head
        P = {0: 1, IL['Pt']: 1}
        Leff = {IL['Pt']: 1} if pa in t10.CLEAN else {IL['L']: 1}
        terms = Counter()
        def add(lcoef, rcoef, k=1):
            for i, u in lcoef.items():
                for j, v in rcoef.items():
                    terms[(i, j)] += k * u * v
        sigp = 'Z' if pa in ZS else ('D' if pa in t10.DG else 'E')
        if q == 1 and s == 1 and (nextr == 1 or lastl == 1):   # B inside a solid run: P resets
            add({0: 1}, V('Z', 1, b), 2)
        elif q == 1 and s == 0 and sigp == 'E':       # B misaligned: the fragile turn (next 1) or after the eat
            add(Leff, {0: 1}, 2)
            if nextr == 1:
                add(P, V('E', s, b), 2)
            else:
                add(P, {IR['VE']: 1}, 2)
            terms[(0, 0)] += 1
        elif q == 2 and sigp == 'Z':     # C misaligned: eats the fragile 1, or sets the new one
            add(Leff, {0: 1}, 2)
            add(P, V('Z', 1, b) if s == 1 else {IR['VZ']: 1}, 2)
            terms[(0, 0)] += 1
        elif q == 3 and sigp == 'D':     # D misaligned, after the eat: the head is a separator
            add(Leff, {0: 1}, 2); add(P, V('Z', s, b), 2); terms[(0, 0)] += 1
        elif q == 0:
            if s == 1 and lastl == 1:
                add({0: 1}, V('Z', 1, b), 2)
            else:
                sig = 'Z' if pa in ZS else ('D' if pa in t10.DG else 'E')
                add(Leff, {0: 1}, 2); add(P, V(sig, s, b), 2)
            terms[(0, 0)] += 1
        elif q == 2 and s == 0:
            add(Leff, {0: 1}, 2); add(P, {IR['VE']: 2}, 2); terms[(0, 0)] += 1
        else:
            add(P, V('ZDE'[q - 1], s, b), 2)
        for (i, j), v in terms.items():
            if i in FL.support[a] and j in FR.support[b]:
                W[cl, i, j] = v
    return W
W = build()
d = max(dl, dr)
al = [0] * (c.kl * 2 * d * d); ar = [0] * (c.kr * 2 * d * d); w = [0] * (c.ncls * d * d)
for (a, x), C in ML.items():
    M = C.T
    for i in range(dl):
        for j in range(dl): al[(a * 2 + x) * d * d + i * d + j] = int(M[i, j])
for (b, x), C in MR.items():
    for i in range(dr):
        for j in range(dr): ar[(b * 2 + x) * d * d + i * d + j] = int(C[i, j])
for cl in range(c.ncls):
    for i in range(dl):
        for j in range(dr): w[cl * d * d + i * d + j] = int(W[cl, i, j])
lev = dict(d=d, l0=[1] + [0] * (d - 1), r0=[1] + [0] * (d - 1), al=al, ar=ar, w=w)
res = Counter(); fails = []
for t in live:
    f = LPL.fall(lev, t)
    res[(f, t in need)] += 1
    if f == 'F': fails.append(t)
print('live %d: %s' % (len(live), dict(res)))
kinds = Counter()
for t in fails:
    a, q, s, b = c.decode(t[1]); a2, q2, s2, b2 = c.decode(t[2])
    kinds[('ABCD'[q], s, 'ABCD'[q2], s2)] += 1
print(kinds.most_common())
for t in fails[:int(sys.argv[3]) if len(sys.argv) > 3 else 30]:
    print('  ', cpipe.show(c, t, c.wl, c.wr))
if os.environ.get('DBG'):
    pat = os.environ['DBG']
    for t in fails:
        if pat in cpipe.show(c, t, c.wl, c.wr):
            right, src, dst, near, far = t
            if right:
                X = LPL.mat(lev, 'w', src).dot(LPL.mat(lev, 'ar', far)); Y = LPL.mat(lev, 'al', near).dot(LPL.mat(lev, 'w', dst))
            else:
                X = LPL.mat(lev, 'al', far).dot(LPL.mat(lev, 'w', src)); Y = LPL.mat(lev, 'w', dst).dot(LPL.mat(lev, 'ar', near))
            print(cpipe.show(c, t, c.wl, c.wr), FL.names, FR.names)
            print('src W\n', LPL.mat(lev, 'w', src)[:dl, :dr]); print('dst W\n', LPL.mat(lev, 'w', dst)[:dl, :dr])
            print('X\n', X[:dl, :dr]); print('Y\n', Y[:dl, :dr])
            a, q, s, b = c.decode(src); print('src left word', c.wl[a], 'parse', piL[a], 'right word', c.wr[b], piR[b])
            a, q, s, b = c.decode(dst); print('dst left word', c.wl[a], 'parse', piL[a], 'right word', c.wr[b], piR[b])
            break
