"""Every within-pair separation n in [n0, n1] at opening class c1: clean
route first; for clean routes whose next pair opens at c1, the exact check.
Prints good routes (exact = clean, next pair opened at c1) with their data
on char 3, and any clean route with 3 or more data.

python3 farscan.py c1 n0 n1
"""
import sys
import band


if __name__ == '__main__':
    c1, n0, n1 = map(int, sys.argv[1:4])
    for n in range(n0, n1 + 1):
        K = 7 * (n // 120 + 1) + 36
        first, data3, opener, ok, same = band.one(c1, n, K, exact=False)
        cand = ok and opener is not None and opener[1] == c1
        if cand or len(data3) >= 3:
            first, data3, opener, ok, same = band.one(c1, n, K, exact=True)
            good = same and opener is not None and opener[1] == c1
            print('c1=%d n=%3d %-28s data %d %-24s opener %-12s exact %s%s' % (
                c1, n, first, len(data3), ','.join(data3), opener, same,
                '  GOOD' if good else ''), flush=True)
