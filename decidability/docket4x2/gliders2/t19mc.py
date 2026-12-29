"""T19 `1LA0RB_1LC1RA_0LD---_0RA0LC`: its macro rules on lists, as in `T19.lean`'s `Mc`.

T19 is T20 with `D0 -> 0RA` for `1LA`, so its W pass, on `C` 0 and `D` 0, writes 1 on both
cells before the F pass goes on (`C:...0 0 -> 1 1`). A *turn* `(l, R)` is `C` just after `B`
wrote the turn's 1: `C` on the first cell of `l`, the 1 and then `R` to its right. Rules
(rightward words, `<1>` the turn's 1):

  1 0^(e+2) (10)^m <1> R  ->  0 Z(1^(e+2) 0^(2m) 1 R)
  1 (10)^m <1>            ->  halt
  (10)^m <1>, blank or 0s beyond  ->  left cycler
  Z as in T20; the wall cycler is the turn with `l` = 0 1 0 0 0 1 ... and nothing right.

The exempt set `C:.*01[0]1` is the turn `([0, 1, 0] + a, [])`: `MacroE` says that the loop
below ends from every such turn.  `python3 t19mc.py N LEN SEED` checks outcomes against the
machine from random exempt configurations; `python3 t19mc.py all LEN` runs every word.
"""
import itertools
import random
import sys
from collections import Counter

T19 = '1LA0RB_1LC1RA_0LD---_0RA0LC'


def mc(l, R, limit=10 ** 7):
    mode = True
    n = 0
    while n < limit:
        n += 1
        if mode:
            if R == [] and l[:6] == [0, 1, 0, 0, 0, 1]:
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
            l, R, mode = [0] + v[e + 1:], [1] * (e + 2) + [0] * (2 * m) + [1] + R, False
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


def simulate_halts(alpha, steps):
    """From the exempt configuration `alpha 0 1 [C0] 1` (alpha nearest first)."""
    tm = {}
    for q, part in enumerate(T19.split('_')):
        for x in range(2):
            a = part[3 * x:3 * x + 3]
            tm[q, x] = None if a[2] == '-' else (int(a[0]), 1 if a[1] == 'R' else -1, ord(a[2]) - 65)
    T = {-3 - i: c for i, c in enumerate(alpha)}
    T[-2] = 0
    T[-1] = 1
    T[0] = 0
    T[1] = 1
    q, p = 2, 0
    for _ in range(steps):
        a = tm[q, T.get(p, 0)]
        if a is None:
            return True
        T[p], d, q = a[0], a[1], a[2]
        p += d
    return False


if __name__ == '__main__':
    if sys.argv[1] == 'all':
        L = int(sys.argv[2])
        c = Counter()
        most = 0
        for bits in itertools.product((0, 1), repeat=L):
            kind, k = mc([0, 1, 0] + list(bits), [])
            c[kind] += 1
            most = max(most, k)
        print(L, dict(c), 'most rules', most)
    else:
        n, length, seed = map(int, sys.argv[1:4])
        rnd = random.Random(seed)
        out = Counter()
        bad = 0
        for _ in range(n):
            alpha = [rnd.randint(0, 1) for _ in range(length)]
            kind, k = mc([0, 1, 0] + alpha, [])
            out[kind] += 1
            if kind == 'limit' or (kind == 'halt') != simulate_halts(alpha, 2_000_000 if kind == 'halt' else 20_000):
                bad += 1
                print('disagree', kind, ''.join(map(str, alpha)))
        print(dict(out), 'disagreements', bad)
