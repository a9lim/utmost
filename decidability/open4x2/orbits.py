"""Arithmetic behind the two machines with two live branches (no machine runs).

  python3 orbits.py [YMAX]

34: y -> floor(4y/3), stop at y = 1 mod 3.  The machine has y = z + 9 >= 10;
    y = 2 is a fixed point and is never reached.
27: u -> 5u/3 (u = 0 mod 3, free) or (5u+26)/3 (u = 2 mod 3, costs one `110`
    of the left word), stop at u = 1 mod 3; u is odd.
Prints the longest stopping times up to YMAX and how many steps of each kind
the record orbits take.
"""
import sys


def tau34(y, limit=10**4):
    t = 0
    while y % 3 != 1:
        y, t = 4 * y // 3, t + 1
        if t > limit:
            return None
    return t


def tau27(u, limit=10**4):
    free = paid = 0
    while u % 3 != 1:
        if u % 3 == 0:
            u, free = 5 * u // 3, free + 1
        else:
            u, paid = (5 * u + 26) // 3, paid + 1
        if free + paid > limit:
            return None
    return free, paid


def main():
    ymax = int(sys.argv[1]) if len(sys.argv) > 1 else 10**6
    best, rec, hist = -1, [], {}
    for y in range(10, ymax + 1):
        t = tau34(y)
        hist[t] = hist.get(t, 0) + 1
        if t > best:
            best = t
            rec.append((y, t))
    print('34: 10 <= y <= %d, longest stopping time %d; records (y, steps):' % (ymax, best), rec[-6:])
    print('    share with stopping time >= k, k = 0..8:',
          ' '.join('%.4f' % (sum(c for t, c in hist.items() if t >= k) / ymax) for k in range(9)))
    best, rec = -1, []
    for u in range(1, ymax + 1, 2):
        f, p = tau27(u)
        if f + p > best:
            best = f + p
            rec.append((u, f, p))
    print('27: odd u <= %d, longest stopping time %d; records (u, free, paid):' % (ymax, best), rec[-6:])


if __name__ == '__main__':
    main()
