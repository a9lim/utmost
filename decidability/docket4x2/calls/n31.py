"""Model of the Calls checks for #31 (mirrors Utmost.Calls `ok`/`check`).

The final form, in `lean/Decidability/M4N2/Narrow/N31/Scan.lean`, is one frame: A on the first
cell of g with a written 1 to its left.  `lead` (length, with a bonus of one on a leading 0)
ranks the scans, and #31's twelve-state cost with the hand proof's `credit - 16` bounds them.

The first version, kept here as `G2`, had two frames (B on the 0 of `0 g`, and A on the 1 of
`1 0 w`), entry sets, and the twelve-state cost read one cell late.  Run this file to check
both.
"""
import itertools

O, I = 0, 1
# ---- #31's twelve-state cost (Cost.lean)
def pick(*xs): return lambda x: xs[x]
c0 = pick(1, 1, 4, 6, 0, 8, 0, 0, 1, 1, 11, 0)
c1 = pick(2, 3, 5, 5, 7, 9, 9, 9, 10, 9, 5, 5)
w0 = pick(7, 9, 0, 0, 3, 0, 5, 0, 2, 0, 0, 10)
w1 = pick(0, 0, 8, 10, 0, 14, 0, 7, 0, 9, 3, 0)
rows = {
 'b': [0x600000440000000, 0x215805006c0a1a000, 0, 0, 0x616000, 0, 0x1b700680540594000, 0,
       0x440000000000000, 0, 0, 0],
 'c': [0x50000e00f00d000553, 0x48000c00d00b0004d1, 0x11000000000600, 0x84001b02801a000594,
       0, 0, 0, 0x18016000000, 0, 0x6c001501601400071a, 0x440, 0],
 'd': [0x80061a59b01900085f, 0x7955985196d771a7dd, 0x616, 0x54001b01c01a000594,
       0x11000000000600000, 0x11000000000, 0x1ba00680840594000, 0x440000018000000000,
       0, 0x6c0021016014000a1a, 0, 0x440000]}
PH = ['b', 'c', 'd']
def credit(q, i, j): return (rows[PH[q]][i] >> (6 * j)) & 63

class Auto:
    def __init__(s, a, z0, d, wt, bonus=lambda c: 0):
        s.a, s.z0, s.d, s.wt, s.bonus = a, z0, d, wt, bonus
    def colorOf(s, pre, c):
        for b in reversed(pre): c = s.d(b, c)
        return c
    def costOf(s, pre, c):
        t = 0
        for b in reversed(pre):
            t += s.wt(b, c); c = s.d(b, c)
        return t

# delayed: state 0 = empty word, 1 + 2*t + h = (colour of tail t, head h)
def full(s): return 0 if s == 0 else (c0 if (s - 1) % 2 == 0 else c1)((s - 1) // 2)
def stepw(s): return 0 if s == 0 else (w0 if (s - 1) % 2 == 0 else w1)((s - 1) // 2)
def enc(t, h): return 1 + 2 * t + h
delayed = Auto(25, 0, lambda b, s: enc(full(s), b), lambda b, s: stepw(s))
def F(q, i, s):
    cr = credit(q, i, full(s))
    return None if cr == 0 else cr - 16 + stepw(s)
def tail_color(s): return 0 if s == 0 else (s - 1) // 2
def head(s): return None if s == 0 else (s - 1) % 2
bT = lambda f: lambda q, ci, cy: F(q, tail_color(ci), cy)
bentry = lambda f, c: (head(c) == O) if f == 0 else (head(c) == I and tail_color(c) in (0, 1, 4, 6, 8, 11))

# length with first-two-letter states: 0 E, 1 O, 2 I, 3 OO, 4 OI, 5 IO, 6 II
def d2(b, c):
    first = {0: None, 1: O, 2: I, 3: O, 4: O, 5: I, 6: I}[c]
    if first is None: return 1 + b
    return 3 + 2 * b + first
lenA = Auto(7, 0, d2, lambda b, c: 2, bonus=lambda c: {3: 2, 5: 1}.get(c, 0))
def first(c): return {0: None, 1: O, 2: I, 3: O, 4: O, 5: I, 6: I}[c]
rT = lambda f: lambda q, ci, cy: (None if (q == 0 and first(cy) != I) or first(cy) is None else 0)
rentry = lambda f, c: (first(c) == O) if f == 0 else (c == 5)

# ---- programs
R = lambda f0, f1, e: ('read', (f0, f1), e)
NONE = ('none',)
G2 = [
  R(R(('jump', 1, [I, O], 2),
      R(('call', 1, [I, O], [I], 1, [('ret', 1, [O], 1), ('stop', 1), ('ret', 2, [O], 1)]),
        ('ret', 2, [O, I, O], 5),
        ('stop', 3)),
      ('stop', 1)),
    NONE, NONE),
  R(NONE,
    R(('call', 0, [O], [O], 1, [('jump', 0, [O], 0), ('ret', 2, [I], 1), ('ret', 0, [I], 1)]),
      NONE,
      ('stop', 2)),
    NONE),
]

def ok(A, T, entry, off, strict, i, ci, pr, c, D):
    k = pr[0]
    if k == 'read':
        (f, e) = pr[1], pr[2]
        if c == A.z0 and not ok(A, T, entry, off, strict, i, ci, e, c, D): return False
        for b in (O, I):
            for c2 in range(A.a):
                if A.d(b, c2) == c and not ok(A, T, entry, off, strict, i, ci, f[b], c2, D + A.wt(b, c2)):
                    return False
        return True
    if k == 'ret':
        _, q, pre, _ = pr
        d = T(i)(q, ci, A.colorOf(pre, c))
        return d is not None and A.costOf(pre, c) + d <= D
    if k == 'stop': return True
    if k == 'none':
        return False
    if k in ('call', 'jump'):
        j, pre = pr[1], pr[2]
        cp = A.colorOf(pre, c)
        if not entry(j, cp): return False
        if strict and not (A.costOf(pre, c) + A.bonus(cp) + off[j] < D + A.bonus(ci) + off[i]):
            return False
        for q in range(3):
            for cy in range(A.a):
                d1 = T(j)(q, cp, cy)
                if d1 is None: continue
                if k == 'call':
                    if not ok(A, T, entry, off, strict, i, ci, pr[5][q], cy, D - A.costOf(pre, c) + d1):
                        return False
                else:
                    d = T(i)(q, ci, cy)
                    if d is None or not d <= d1 + D - A.costOf(pre, c): return False
        return True
    raise ValueError(k)

def check(A, T, entry, off, strict):
    bad = []
    for i in range(2):
        for c in range(A.a):
            if entry(i, c) and not ok(A, T, entry, off, strict, i, c, G[i], c, 0):
                bad.append((i, c))
    return bad

G = G2
print('two frames: ranked  fails at', check(lenA, rT, rentry, [0, 0], True))
print('two frames: bounded fails at', check(delayed, bT, bentry, [0, 0], False))

# ---- one frame: A on the first cell of g, a written 1 to its left
G = [R(('call', 0, [], [O], 3, [('jump', 0, [], 1), ('ret', 2, [I], 0), ('ret', 0, [I], 0)]),
       R(('call', 0, [], [O, I], 2,
          [('call', 0, [], [I], 1, [('ret', 1, [O], 0), ('stop', 1), ('ret', 2, [O], 0)]),
           ('ret', 2, [O, I], 1), ('ret', 1, [O, I], 1)]),
         ('ret', 2, [O, I, O], 3),
         ('stop', 2)),
       ('stop', 0))]
cost12 = Auto(12, 0, lambda b, c: c0(c) if b == O else c1(c), lambda b, c: w0(c) if b == O else w1(c))
T12 = lambda f: lambda q, ci, cy: None if credit(q, ci, cy) == 0 else credit(q, ci, cy) - 16
lead = Auto(3, 0, lambda b, c: 1 + b, lambda b, c: 1, bonus=lambda c: 1 if c == 1 else 0)
TL = lambda f: lambda q, ci, cy: None if cy == 0 or (q == 0 and cy == 1) else -1
def check1(A, T, strict):
    return [c for c in range(A.a) if not ok(A, T, lambda f, c: True, [0], strict, 0, c, G[0], c, 0)]
print('one frame:  ranked  fails at', check1(lead, TL, True))
print('one frame:  bounded fails at', check1(cost12, T12, False))
