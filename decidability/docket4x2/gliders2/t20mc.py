"""The rules of `Mc` in `lean/Decidability/M4N2/Gliders/T20.lean`, run on lists.

Lists are half-tapes nearest cell first, as in Lean.  `mc(l, R)` follows the rules from the turn
`Tn l R` until a terminal rule (halt, left cycler, right glider, wall cycler) and returns its
name and the number of rules used.  `python3 t20mc.py N LEN SEED` runs it from N random exempt
configurations `w [B s] 1` (|w| = LEN) and compares each outcome with a direct simulation of the
machine: halting there must be the `halt` rule here, and running on must be one of the others.
`MacroE0` and `MacroE1` say that this loop always ends.
"""
import random
import sys
from collections import Counter

T20 = '1LA0RB_1LC1RA_0LD---_1LA0LC'


def mc(l, R, limit=10 ** 7):
    mode = True
    n = 0
    while n < limit:
        n += 1
        if mode:
            if R == [] and l[:7] == [0, 1, 0, 0, 0, 0, 1]:
                return 'cyc', n
            m = 0
            while l[2 * m:2 * m + 2] == [0, 1]:
                m += 1
            rest = l[2 * m:]
            if rest in ([], [0]):
                return 'left', n
            if rest[0] == 1:
                return 'halt', n
            v = rest[2:]
            e = 0
            while e < len(v) and v[e] == 0:
                e += 1
            if e == len(v):
                return 'left', n
            g = e + 2
            alpha = v[e + 1:]
            if g % 2 == 1:
                b = (g - 3) // 2
                l, R = [0, 1] * (b + 1) + [0] + alpha, [0] * (2 * m) + [1] + R
            else:
                a = (g - 2) // 2
                l, mode = [0, 1] + [0] * (2 * m + 1) + [0, 1] * a + [0] + alpha, False
        else:
            if R == []:
                mode = True
            elif R[0] == 0:
                R, mode = R[1:], True
            else:
                j = 1
                while j < len(R) and R[j] == 0:
                    j += 1
                if j == len(R):
                    return 'glider', n
                l, R = [0, 1] + [0] * (j - 1) + l, R[j + 1:]
    return 'limit', n


def simulate_halts(w, s, steps):
    tm = {}
    for q, part in enumerate(T20.split('_')):
        for x in range(2):
            a = part[3 * x:3 * x + 3]
            tm[q, x] = None if a[2] == '-' else (int(a[0]), 1 if a[1] == 'R' else -1, ord(a[2]) - 65)
    T = {-1 - i: c for i, c in enumerate(w)}
    T[0] = s
    T[1] = 1
    q, p = 1, 0
    for _ in range(steps):
        a = tm[q, T.get(p, 0)]
        if a is None:
            return True
        T[p], d, q = a[0], a[1], a[2]
        p += d
    return False


if __name__ == '__main__':
    n, length, seed = map(int, sys.argv[1:4])
    rnd = random.Random(seed)
    out = Counter()
    bad = 0
    most = 0
    for _ in range(n):
        w = [rnd.randint(0, 1) for _ in range(length)]
        s = rnd.randint(0, 1)
        kind, k = mc(list(w), [1]) if s == 0 else mc([0, 1] + w, [])
        most = max(most, k)
        out[kind] += 1
        if kind == 'limit' or (kind == 'halt') != simulate_halts(w, s, 2_000_000 if kind == 'halt' else 20_000):
            bad += 1
            print('disagree', kind, ''.join(map(str, w)), s)
    print(dict(out), 'disagreements', bad, 'most rules', most)
