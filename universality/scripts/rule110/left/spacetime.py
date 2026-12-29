"""Glider-level space-time picture: cells inside ether patches print as
'.', the rest as '#' ('+' where the row is all zero background).  Every
EVERY-th row, columns [X0, X0 + WIDTH) of the given rows (absolute cells),
optionally compressed by taking 2 cells per character."""
from r110 import patches

def mask_row(r, lo, hi, minrun=3):
    m = ['#'] * (hi - lo)
    for a, b, p in patches(r, max(lo - 20, 0), min(hi + 20, len(r)), minrun=minrun):
        for k in range(max(a, lo), min(b, hi)):
            m[k - lo] = '.'
    return m

def picture(rows, times, X0, width, squeeze=2, label=None):
    out = []
    for t in times:
        m = mask_row(rows[t], X0, X0 + width)
        if squeeze > 1:
            m = ['#' if '#' in m[i:i + squeeze] else '.' for i in range(0, len(m), squeeze)]
        out.append('%5d ' % t + ''.join(m))
    return '\n'.join(out)
