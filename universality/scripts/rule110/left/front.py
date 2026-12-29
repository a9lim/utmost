"""Rule 110's left front: zeros | prefix | right part.

Usage: python front.py T DEPTH right [prefix]
  right: 'ether:PHASE' (ether far to the right, cut at the prefix) or
         'zeros' (nothing after the prefix: the finite case).
  prefix: a cell string (default empty).

Reports
  * the front-frame period: the least p (a power of two up to 1024 is
    tried, then any p <= 1024) with row_T[f_T + o] = row_{T-p}[f_{T-p} + o]
    for every offset o < DEPTH (f = leftmost 1);
  * the defects (ether-patch boundaries) between the front and the cells
    the right cut could have reached, with Cook widths;
  * for the defects, their emission times, extrapolated back along the A
    line (x = x_T - 2/3 (T - t)) to where it meets the front (x = f_t).
"""
import sys
from r110 import *


def setup(T, right, prefix=''):
    off = T + 40
    if right.startswith('ether'):
        ph = int(right.split(':')[1]) if ':' in right else 0
        L = 3 * T + 200
        s = '0' * off + prefix + ether(L, ph) + '0' * 20
        trust = off + len(prefix) + L - T - 20     # right cut light cone
    else:
        s = '0' * off + prefix + '0' * 20
        trust = len(s)
    return s, off, trust


def evolve(s, T, keep):
    W = len(s)
    x, sn = run(from_str(s), W, T, keep=set(keep))
    return {t: to_str(v, W) for t, v in sn.items()}, W


def front_period(rows, T, depth, pmax=1024):
    def win(t):
        r = rows[t]
        f = r.index('1')
        return r[f:f + depth]
    w = win(T)
    for p in range(1, pmax + 1):
        if T - p in rows and win(T - p) == w:
            return p
    return None


def main():
    T = int(sys.argv[1]); depth = int(sys.argv[2]); right = sys.argv[3]
    prefix = sys.argv[4] if len(sys.argv) > 4 else ''
    s, off, trust = setup(T, right, prefix)
    keep = list(range(T - 1024, T + 1))
    rows, W = evolve(s, T, keep)
    p = front_period(rows, T, depth)
    r = rows[T]; f = r.index('1')
    print('front at', f - off, 'front-frame period at depth <', depth, ':', p)
    d = defects(r, f, min(trust, W))
    print('defects (pos rel. original cut, cells, Cook width):')
    print([(a - off - len(prefix), b - a, w) for a, b, pl, pr, w in d][:60])
    # emission times: A line x(t) = a - 2/3 (T - t) meets front x = f + (T - t)
    em = []
    for a, b, pl, pr, w in d:
        # f - (T - t) = a - 2/3 (T - t)  ->  T - t = 3 (a - f) / 5
        em.append(T - 3 * (a - f) / 5)
    print('emission times (A-speed extrapolation):', [round(e, 1) for e in em][:60])
    gaps = [round(em[i] - em[i + 1], 1) for i in range(len(em) - 1)]
    print('emission gaps:', gaps[:60])


if __name__ == '__main__':
    main()
