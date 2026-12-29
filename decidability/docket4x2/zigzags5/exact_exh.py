# The Lean-level lemmas, checked on arbitrary wf states (with J / J_D only).
import sys, random, collections
from absm import *
def rb(rng, k, gmax): return tuple((rng.choice([1,1,1,2,2,3,4,5]), rng.randint(2, gmax)) for _ in range(k))
def iF(P, U):
    if P: return 1 if P[-1][1] % 2 == 1 else 0
    if U: return 1 if ty(U) == 0 else 0
    return 0
def cU(g0, U):
    while len(U) >= 2: g0 = U[0][1]; U = U[1:]
    n, h = U[0]
    return 2 if (h % 2 == 0 and n == 1 and g0 == 3) else 0
def cP(P):
    if not P: return 0
    n, g = P[0]
    if ty(P) == 0: return -4 if n >= 2 else (-2 if g >= 4 else 0)
    return -2 if n == 1 else 0
def PhiB(s):
    d, P, e, U = s
    return iF(P, U) + SigP(P) + SigU(U) + (cU(d + e, U) if U else cP(P))
def PsiD(D):
    t, P, e, U = D
    I = (1 if P[-1][1] % 2 == 1 else 0) if P else (1 if U else 0)
    return I + SigP(P) + SigU(U) + (cU(t + e - 2, U) if U else cP(P)) - (2 if U else 0)
def J(s): d, P, e, U = s; return e % 2 == 0 or d + e >= 4
def JD(D): t, P, e, U = D; return t >= 3 and (e % 2 == 0 or t + e >= 5)
def wfD(D):
    t, P, e, U = D
    return t >= 3 and t % 2 == ty(P) and e % 2 == ty(U) and all(n >= 1 and g >= 2 for n, g in P + U)
rng = random.Random(int(sys.argv[1])); K = int(sys.argv[2])
cnt = collections.Counter(); ex = collections.defaultdict(list)
def note(key, ok, x):
    cnt[key + (ok,)] += 1
    if not ok and len(ex[key]) < 3: ex[key].append(x)
assert all(PhiB(s) == phi(s) for s in [(3, ((1,3),), 0, ()), (5, (), 1, ((1, 4),))])
import itertools
BL=[(n,g) for n in range(1,5) for g in range(2,7)]
LS=[()]+[(x,) for x in BL]+[(x,y) for x in BL for y in BL]
def one(P, U, d, e):
    s = (d, P, e, U)
    if wf(s) and J(s):
        note(('Phi>=0',), PhiB(s) >= 0, s)
        if d >= 3: note(('Phi=phi',), PhiB(s) == phi(s), s)
        r = bevent(s)
        if r[0] == 'unit':
            kind, t = r[1], r[2]
            if kind == 'LC1s':
                cy = cycle(s); s2 = cy[-1][1]
                note(('LC1s-comp',), PhiB(s2) < PhiB(s) and J(s2) and wf(s2) and s2[0] >= 3, (s, s2))
            elif kind == 'LB1' and len(P) == 1 and not U:
                cy = cycle(s); s2 = cy[-1][1]
                note(('LB1-term',), not s2[1] and not s2[3], (s, s2))
            else:
                note(('unit', kind), PhiB(t) <= PhiB(s) and sigma(t) < sigma(s) and J(t) and wf(t), (s, t))
        elif r[0] == 'turn' and (P or U):
            kind, D = r[1], r[2]
            if kind == 'sea': ok = PsiD(D) + 1 <= PhiB(s)
            else: ok = PsiD(D) <= PhiB(s) and sigma(D) < sigma(s)
            note(('turn', kind), ok and wfD(D) and JD(D), (s, D, PhiB(s), PsiD(D)))
    # D-states
    t = d + 2; Dst = (t, P, e, U)
    if wfD(Dst) and JD(Dst):
        r = devent(Dst)
        if r[0] == 'cross':
            D2 = r[1]
            note(('cross',), PsiD(D2) <= PsiD(Dst) and sigma(D2) < sigma(Dst) and JD(D2) and wfD(D2), (Dst, D2))
        else:
            s2 = r[1]
            note(('R1',), PhiB(s2) <= PsiD(Dst) and sigma(s2) <= sigma(Dst) and J(s2) and wf(s2) and s2[0] >= 4, (Dst, s2, PsiD(Dst), PhiB(s2)))

for P in LS:
  for U in LS:
    for d in range(1,7):
      for e in range(0,7): one(P, U, d, e)
for k in sorted(cnt, key=str): print(k, cnt[k])
for k in ex: print(k, ex[k])
