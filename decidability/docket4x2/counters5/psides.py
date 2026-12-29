#!/usr/bin/env python3
"""Run-length sides times a parity bit (the parity of the cell, counted from the first 1), for
`utmost rank --sweep`: the digit grid of a T15 counter is one parity class of the left half.

    psides.py LSPEC RSPEC [--lpar] [--rpar] > sides.txt
"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..')); sys.path.insert(0, HERE)
import runsides as RS
from t15lp import product

PAR = [0, 1, 2, 1, 1, 2]   # 0 blank; 1, 2 the parity after the first 1


def side(spec, par):
    k, d = RS.auto(spec)
    return product(d, PAR) if par else d


if __name__ == '__main__':
    ls, rs = sys.argv[1], sys.argv[2]
    dl = side(ls, '--lpar' in sys.argv); dr = side(rs, '--rpar' in sys.argv)
    print('%d\t%d\t%s\t%s' % (len(dl) // 2, len(dr) // 2, ','.join(map(str, dl)), ','.join(map(str, dr))))


def trail_auto():
    """Reads a right half from the far end and tracks whether, since the last run of two or more
    0s (or the blank far end), every 1 has been on one parity, the trail's: states
    (z, q, clean), z the current 0-run (0, 1, 2 or more), q whether the last cell read has the
    trail's parity. State 0 is the blank far end."""
    st = ['blank']; idx = {'blank': 0}; d = []
    def get(s):
        if s not in idx:
            idx[s] = len(st); st.append(s)
        return idx[s]
    i = 0
    while i < len(st):
        s = st[i]
        for x in (0, 1):
            if s == 'blank':
                t = 'blank' if x == 0 else (0, 1, True)
            else:
                z, q, clean = s
                if x == 1 and z >= 2:
                    t = (0, 1, True)
                else:
                    q2 = 1 - q
                    c2 = clean and not (x == 1 and q2 == 0)
                    z2 = 0 if x == 1 else min(z + 1, 2)
                    t = (z2, q2, c2)
            d.append(get(t))
        i += 1
    return d


def window_auto(k):
    """The last `k` cells read (the `k` nearest the head), blank-padded: state 0 is all blank."""
    st = [(0,) * k]; idx = {st[0]: 0}; d = []
    i = 0
    while i < len(st):
        s = st[i]
        for x in (0, 1):
            t = s[1:] + (x,)
            if t not in idx:
                idx[t] = len(st); st.append(t)
            d.append(idx[t])
        i += 1
    return d
