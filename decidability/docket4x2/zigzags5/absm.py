# T13's wall cycle in the (d, P, e, U) block model used by the Lean (zigzags §18).
# B-state (d, P, e, U): B on a 0; P's top wall d cells left, U's first wall e cells right.
# Blocks (n, g): n walls, g = gap to the next block out (P: leftward, U: rightward).
# D-state (tau, Pm, e, U): D on a 0 after a turn.
import sys, random, collections
sys.path.insert(0, __import__('os').path.join(__import__('os').path.dirname(__file__), '..', 'zigzags4'))
import measure as M
from wallmodel import right_sweep

def ty(bs):
    t = 0
    for (n, g) in reversed(bs): t = t + g + 1
    return t % 2

def bnorm(d, e):
    while d >= 3: d -= 2; e += 2
    return d, e

def bevent(s):
    """one event from a B-state: ('unit', kind, B') | ('turn', kind, D) | ('halt',)"""
    d, P, e, U = s
    d, e = bnorm(d, e)
    if d == 2:
        n, g = P[0]; Pr = P[1:]
        if n == 1: return ('unit', 'LB1', (g - 1, Pr, 0, ((1, e + 3),) + U))
        if n >= 4: D = (5, ((n - 3, g),) + Pr)
        elif n == 3: D = (4 + g, Pr)
        elif g >= 3: D = (4, ((1, g - 1),) + Pr)
        elif Pr: D = (4, ((Pr[0][0] + 1, Pr[0][1]),) + Pr[1:])
        else: D = (4, ())
        return ('turn', 'LB0', D + (e, U))
    if not P: return ('turn', 'sea', (4, (), e, U))
    n, g = P[0]; Pr = P[1:]
    if n >= 2:
        if n >= 4: D = (4, ((n - 3, g),) + Pr)
        elif n == 3: D = (3 + g, Pr)
        elif g >= 3: D = (3, ((1, g - 1),) + Pr)
        elif Pr: D = (3, ((Pr[0][0] + 1, Pr[0][1]),) + Pr[1:])
        else: D = (4, ())
        return ('turn', 'LC0', D + (e, U))
    if g == 2: return ('halt',)
    if g == 3:
        V = ((1, 2), (1, e + 2)) + U
        if not Pr: return ('unit', 'LC1s', (1, (), 0, V))
        n2, g2 = Pr[0]
        if n2 >= 2: return ('unit', 'LC1b', (1, ((n2 - 1, g2),) + Pr[1:], 0, V))
        return ('unit', 'LC1', (g2, Pr[1:], 0, V))
    if g >= 6: D = (4, ((2, g - 4),) + Pr)
    elif g == 5:
        D = (4, ((Pr[0][0] + 2, Pr[0][1]),) + Pr[1:]) if Pr else (4, ())
    else:
        n2, g2 = Pr[0]
        D = (4, ((1, 2), (n2 - 1, g2)) + Pr[1:]) if n2 >= 2 else (4, ((1, g2 + 1),) + Pr[1:])
    return ('turn', 'LC1*', D + (e, U))

def devent(s):
    """one event from a D-state: ('cross', D') | ('R1', B)"""
    t, Pm, e, U = s
    while e >= 2: t += 2; e -= 2
    if e == 0:
        if not U: return ('R1', (t + 1, Pm, 0, ()))
        n, h = U[0]
        if n >= 2: return ('R1', (t + 1, Pm, 0, ((n - 1, h),) + U[1:]))
        return ('R1', (t + 1, Pm, h - 1, U[1:]))
    n, h = U[0]
    return ('cross', (4, ((n, t - 1),) + Pm, h - 2, U[1:]))

def cycle(s):
    """events of one cycle from a B-state: list of (kind, state-after); None on halt"""
    out = []
    while True:
        r = bevent(s)
        if r[0] == 'halt': return None
        if r[0] == 'unit': out.append((r[1], r[2])); s = r[2]; continue
        out.append((r[1], r[2])); D = r[2]; break
    while True:
        r = devent(D)
        if r[0] == 'cross': out.append(('cross', r[1])); D = r[1]; continue
        out.append(('R1', r[1])); return out

# --- walls <-> blocks -------------------------------------------------------
def to_walls(s):
    """B-state -> (L, H, I, x) with L = 0"""
    d, P, e, U = s
    pos = []; p = 0
    for (n, g) in reversed(P):
        p += g; pos.extend(range(p, p + n)); p += n - 1
    x = p + d
    q = x + e
    for (n, h) in U:
        pos.extend(range(q, q + n)); q += n - 1 + h
    H = q if U else x + e
    I, _, _ = M.types(0, pos)
    return 0, H, I, x

def blocksof(I):
    return [[k for k, _ in b] for b in M.blocks(I)]

def from_walls(L, H, I, x):
    bl = blocksof(I)
    Pb = [b for b in bl if b[0] < x]; Ub = [b for b in bl if b[0] >= x]
    P = []; prev = L
    for b in Pb: P.append((len(b), b[0] - prev)); prev = b[-1]
    P = tuple(reversed(P))
    d = x - prev
    U = []
    for i, b in enumerate(Ub):
        nxt = Ub[i + 1][0] if i + 1 < len(Ub) else H
        U.append((len(b), nxt - b[-1]))
    e = (Ub[0][0] if Ub else H) - x
    return (d, P, e, tuple(U))

def wf(s):
    d, P, e, U = s
    return d >= 1 and (d + 1) % 2 == ty(P) and e % 2 == ty(U) and all(n >= 1 and g >= 2 for n, g in P + U)

# --- measure ---------------------------------------------------------------
def SigP(P): return sum(2 * n + 2 for n, g in P)
def SigU(U):
    t = 0
    for i, (n, h) in enumerate(U):
        t += 2 * n + (2 if ty(U[i:]) == 1 else 0)
    return t
def Ifirst(P, U):
    if P: return 1 if P[-1][1] % 2 == 1 else 0
    if U: return 1 if ty(U) == 0 else 0
    return 0
def cterm(d, P, e, U):
    if U:
        n, h = U[-1]
        gap = U[-2][1] if len(U) >= 2 else d + e
        return 2 if (h % 2 == 0 and n == 1 and gap == 3) else 0
    if P:
        n, g = P[0]
        if ty(P) == 0: return -4 if n >= 2 else (-2 if g >= 4 else 0)
        return -2 if n == 1 else 0
    return 0
def phi(s):
    d, P, e, U = s
    return Ifirst(P, U) + SigP(P) + SigU(U) + cterm(d, P, e, U)
def hP(P):
    h = 0
    for n, g in reversed(P): h += g + n - 1
    return h
def sigma(s):
    d, P, e, U = s
    t = 0; h = 0
    for n, g in reversed(P): t += 2 ** (h + g) * (2 ** n - 1); h += g + n - 1
    b = h + d + e
    for n, hh in U: t += 2 ** b * (2 ** n - 1); b += n - 1 + hh
    return t




