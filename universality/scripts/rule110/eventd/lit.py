"""The front's own stream reaching a W wall, with and without a C parked
next to the wall.  Row: the front's exact eventual pattern (state 3 or 4)
to depth D, ether, optionally a C1/C2/C3 at d cells, ether, the wall cut at
phase q, gap g after the C.  Reports when R110D63's event fires.

python3 -I lit.py
"""
import sys, os
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'left'))
from chain import build_chain
from r110 import ES

def step(x): return (x ^ (x << 1)) | (x & ~(x >> 1))
def E_at(x, y):
    if x & 7 != 3: return False
    k = (~y & (y + 1)).bit_length() - 1
    return k >= 2 and (y >> k) & 3 == 0
def first_E(x, T):
    for t in range(T):
        y = step(x)
        if E_at(x, y): return t
        x = y
    return None

def row_for(state, specs, end, q, D=700):
    row, pos = build_chain(state, D, specs, end + 200)
    # phase of the ether right of everything: find p with row[k] = ES[(k - p) % 14]
    k0 = end + 100
    i = k0
    while row[i:i + 14] != ES:
        i += 1
    p = i % 14
    # cut at the first cell >= end whose ether index (k - p) % 14 == q
    k = end
    while (k - p) % 14 != q:
        k += 1
    assert row[k] == '1'
    return row[:k + 1], pos

if __name__ == '__main__':
    T = 6000
    for state in (3, 4):
        ctrl = Counter()
        for q in (3, 7, 9, 11, 13):
            row, _ = row_for(state, [], 700 + 900, q)
            ctrl[first_E(int(row, 2), T)] += 1
        print('state', state, 'no C, first E:', dict(ctrl))
        for c in ('C1', 'C2', 'C3'):
            res = Counter(); ex = []
            for d in range(300, 300 + 14 * 6, 3):
                for g in (0, 4, 8, 12, 20, 40):
                    for q in (3, 9):
                        row, pos = row_for(state, [(c, d)], 700 + d + 20 + g, q)
                        e = first_E(int(row, 2), T)
                        res[e is not None] += 1
                        if e is not None and len(ex) < 4: ex.append((d, g, q, e))
            print('state', state, c, 'fires:', dict(res), ex)
