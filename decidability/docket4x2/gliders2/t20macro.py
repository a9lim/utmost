"""T20 `1LA0RB_1LC1RA_0LD---_1LA0LC`: the run as macro steps between Z turns.

A *Z turn* is `B` on a 0 at cell x (it writes 1 there and turns left) with 0 at x-1 and 1 at
x-2.  The state is (L, k, R, x): L the gaps between the 1s left of x, nearest first, from the 1
at x-2 (the last 1 of L is the leftmost 1 of the tape); k the zeros between x and the next 1
to its right (None if nothing is right of x); R the further gaps right of that 1 (its last 1
is the wall).  `turn` gives the next Z turn, or how the run ends: 'halt', 'left' (left
cycler), 'right' (right glider); its third value is 'E1' or 'E0' when the Z pass on the way
met the wall (B one cell short of the rightmost 1, the exempt set `B:.*[.]1`).  In words
(rightward, `<1>` the 1 the turn writes):

  odd   1 0^(2a+1) (10)^m <1> b  ->  0 (10)^a <1> 0^(2m) 1 b       (the turn moves left)
  even  1 0^(2a+2) (10)^m <1> b  ->  0 (10)^a 0^(2m+1) 1 0 Z(b)    (Z goes on to the right)
  zero  1 (10)^m <1>             ->  halt
  Z(1 0^j 1 b) = 0^j 1 0 Z(b);  Z(0 b) = a turn on that 0;  Z(1 0^inf) = right glider.

`python3 t20macro.py check N LEN SEED` runs N random E configurations `w [B s] 1` with |w| = LEN
cell by cell and checks every Z turn against `turn`.  `python3 t20macro.py lex N LEN SEED`
checks that the tape, read from the left, falls lexicographically at every macro step, and
counts E events and how many in a row leave the leftmost cell visited where it was.
"""
import random
import sys
from collections import Counter

T20 = '1LA0RB_1LC1RA_0LD---_1LA0LC'


def parse(m):
    tm = {}
    for q, part in enumerate(m.split('_')):
        for s in range(2):
            a = part[3 * s:3 * s + 3]
            tm[q, s] = None if a[2] in '-Z' else (int(a[0]), 1 if a[1] == 'R' else -1, ord(a[2]) - 65)
    return tm


def bump(lp):
    return [1 + lp[0]] + lp[1:] if lp else []


def turn(L, k, R, x):
    m = 1
    i = 0
    while i < len(L) and L[i] == 1:
        m += 1
        i += 1
    if i == len(L):
        return ('left', None, None)
    g = L[i]
    lp = L[i + 1:]
    if g == 0:
        return ('halt', None, None)
    if g % 2 == 1:
        a = (g - 1) // 2
        return ('T', ([1] * (a - 1) + bump(lp), 2 * m, ([k] + R) if k is not None else [], x - 2 * m - 1), None)
    a = (g - 2) // 2
    if a >= 1:
        base = [2 * m + 2] + [1] * (a - 1) + bump(lp)
    else:
        base = ([2 * m + 2 + lp[0]] + lp[1:]) if lp else []
    if k is None:
        return ('T', (base, None, [], x + 1), 'E1')
    if k >= 1:
        return ('T', (base, k - 1, R, x + 1), 'E0' if (k == 1 and not R) else None)
    js = []
    rr = list(R)
    xx = x + 1
    while True:
        if not rr:
            return ('right', None, None)
        j = rr.pop(0)
        js.append(j)
        xx += j + 2
        ln = [1 + jj for jj in reversed(js)] + base
        if not rr:
            return ('T', (ln, None, [], xx), 'E1')
        g2 = rr.pop(0)
        if g2 >= 1:
            return ('T', (ln, g2 - 1, rr, xx), 'E0' if (g2 == 1 and not rr) else None)


def state_of(T, x):
    """The macro state of a tape (dict cell -> symbol) with B on 0 at x, or None."""
    ones = sorted(p for p, v in T.items() if v)
    left = [p for p in ones if p < x][::-1]
    right = [p for p in ones if p > x]
    if not (left and left[0] == x - 2):
        return None
    L = [left[i] - left[i + 1] - 1 for i in range(len(left) - 1)]
    k = (right[0] - x - 1) if right else None
    R = [right[i + 1] - right[i] - 1 for i in range(len(right) - 1)]
    return (L, k, R, x)


def ones(st):
    L, k, R, x = st
    out = [x - 2]
    p = x - 2
    for g in L:
        p -= g + 1
        out.append(p)
    if k is not None:
        p = x + k + 1
        out.append(p)
        for g in R:
            p += g + 1
            out.append(p)
    return sorted(out)


def is_wall_cycler(st):
    L, k, R, x = st
    return k is None and not R and L[:1] == [4]


def check(n, length, seed):
    tm = parse(T20)
    rnd = random.Random(seed)
    steps = 0
    for _ in range(n):
        w = [rnd.randint(0, 1) for _ in range(length)]
        T = {i - length: w[i] for i in range(length)}
        T[0] = rnd.randint(0, 1)
        T[1] = 1
        q, p, pred = 1, 0, None
        for _ in range(40 * length * length + 2000):
            v = T.get(p, 0)
            if q == 1 and v == 0:
                st = state_of(T, p)
                if st is not None:
                    assert pred is None or pred == ('T', st), (pred, st)
                    r = turn(*st)
                    steps += 1
                    pred = (r[0], r[1]) if r[0] == 'T' else (r[0], None)
                else:
                    assert pred is None, ('no state after a macro step', pred)
            a = tm[q, v]
            if a is None:
                assert pred is None or pred[0] == 'halt', pred
                break
            wr, d, q = a
            T[p] = wr
            p += d
            nz = [c for c, s in T.items() if s]
            if q == 0 and nz and p < min(nz) and T.get(p, 0) == 0:
                assert pred is None or pred[0] == 'left', pred
                break
            if q == 0 and nz and p > max(nz) and T.get(p - 1, 0) == 1:
                assert pred is None or pred[0] == 'right', pred
                break
    print('macro steps checked:', steps)


def lexcmp(a, b):
    i = 0
    while i < len(a) and i < len(b) and a[i] == b[i]:
        i += 1
    if i == len(a) and i == len(b):
        return 0
    if i == len(b):
        return 1
    if i == len(a):
        return -1
    return 1 if a[i] < b[i] else -1


def first_state(w, s, tm):
    length = len(w)
    T = {i - length: w[i] for i in range(length)}
    T[0] = s
    T[1] = 1
    q, p = 1, 0
    for _ in range(10000):
        v = T.get(p, 0)
        if q == 1 and v == 0:
            st = state_of(T, p)
            if st:
                return st
        a = tm[q, v]
        if a is None:
            return None
        wr, d, q = a
        T[p] = wr
        p += d
        if p < -length - 3 or p > 50:
            return None
    return None


def lex(n, length, seed):
    tm = parse(T20)
    rnd = random.Random(seed)
    bad = 0
    pairs = 0
    run = Counter()
    nev = Counter()
    for _ in range(n):
        w = [rnd.randint(0, 1) for _ in range(length)]
        st = first_state(w, rnd.randint(0, 1), tm)
        if not st:
            continue
        f = 10 ** 9
        fs = []
        while True:
            L, k, R, x = st
            i = 0
            while i < len(L) and L[i] == 1:
                i += 1
            if i < len(L):
                f = min(f, x - 2 - sum(L[:i + 1]) - (i + 1))
            r = turn(*st)
            if r[0] != 'T':
                break
            if lexcmp(ones(st), ones(r[1])) != 1:
                bad += 1
            pairs += 1
            st = r[1]
            if r[2]:
                if is_wall_cycler(st):
                    break
                fs.append(f)
        nev[len(fs)] += 1
        c = best = 0
        for a, b in zip(fs, fs[1:]):
            c = 0 if b < a else c + 1
            best = max(best, c)
        run[best] += 1
    print('macro steps', pairs, 'not lexicographically smaller', bad)
    print('E events after the first:', sorted(nev.items()))
    print('longest run of E events that visit no new cell:', sorted(run.items()))


if __name__ == '__main__':
    {'check': check, 'lex': lex}[sys.argv[1]](*map(int, sys.argv[2:5]))
