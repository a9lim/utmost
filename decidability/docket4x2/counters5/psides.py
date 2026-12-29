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
