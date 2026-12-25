"""Nerode-class growth from brute-force data: hints at (non-)regularity."""
import sys, itertools
from collections import defaultdict

def load(name, lmax=8):
    H = {}
    for L in range(1, lmax + 1):
        with open(f'data/{name}_L{L}.txt') as f:
            for line in f:
                q, h, cells, steps = line.split()
                q = int(q); h = int(h); steps = int(steps)
                c = tuple(int(x) for x in cells)
                left = c[:h][::-1]
                right = c[h + 1:]
                H[(q, left, c[h], right)] = steps
    return H

def words(n, maxlen):
    out = [()]
    for L in range(1, maxlen + 1):
        for w in itertools.product(range(n), repeat=L):
            if w[-1] != 0:
                out.append(w)
    return out

def table(H, nstates=2, nsym=3, lmax=8, side='left'):
    res = {}
    for a in range(0, lmax):
        for b in range(0, lmax - a):
            us = words(nsym, a)
            rs = words(nsym, b)
            rows = set()
            for u in us:
                row = []
                for q in range(nstates):
                    for s in range(nsym):
                        for r in rs:
                            key = (q, u, s, r) if side == 'left' else (q, r, s, u)
                            row.append(H[key] > 0)
                rows.add(tuple(row))
            res[(a, b)] = len(rows)
    return res

if __name__ == '__main__':
    name = sys.argv[1]
    lmax = int(sys.argv[2]) if len(sys.argv) > 2 else 8
    H = load(name, lmax)
    for side in ('left', 'right'):
        res = table(H, lmax=lmax, side=side)
        print(f'{name} {side} words: rows=word length<=a, cols=experiment length<=b; entry=#distinct classes')
        print('      ' + ' '.join(f'b={b:<3d}' for b in range(lmax)))
        for a in range(lmax):
            print(f'a={a}:  ' + ' '.join(f'{res[(a,b)]:<5d}' for b in range(lmax - a)))
