"""The wall's history as letters, for W, D hits and A hits.
Letter per row = the row's last k cells (k=3: 111 001 011 101).  Reports the
first E (eventD) time, the first 'E3' (row ends 00011) and 'E6' (row ends 1^6)
times, and the block string (s = 111,101; l = 111,001,011) around the hit."""
import sys
sys.path[:0] = ['../wall', '../engine']
from lib import compose, SPEC
from d63fast import step, E_at
def E3(x): return x & 31 == 3
def E6(x): return x & 63 == 63
def blocks_of(rows):
    out = []; i = 0
    suf = [r & 7 for r in rows]
    s = ''
    for t in range(1, len(suf)):
        if suf[t] == 5: s += 's'
        elif suf[t] == 1: s += 'l'
    return s
def run(row, T):
    x = int(row, 2); rows = []
    fe = f3 = f6 = None
    for t in range(T):
        y = step(x)
        if fe is None and E_at(x, y): fe = t
        if f3 is None and E3(x): f3 = t
        if f6 is None and E6(x): f6 = t
        rows.append(x); x = y
    return rows, fe, f3, f6
if __name__ == '__main__':
    from collections import Counter
    c = Counter()
    for nm in ('D1', 'D2', 'A'):
        for j in range(SPEC[nm][0]):
            for gap in range(14):
                row = compose([('ether', 0, 84), ('g', nm, j, 0), ('wall', 3, 30 + gap)]).lstrip('0')
                rows, fe, f3, f6 = run(row, 600)
                c[(nm, fe is not None, fe == f3, f6 is not None and fe is not None and f6 == fe - 2)] += 1
    for k, v in sorted(c.items()): print(k, v)
