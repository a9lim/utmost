"""Any sweep table (PAD=1: start with a pad cell, as `R110.D63.halts_iff` does) against Rule 110, with its own simulator: every N-cell
row (bare, and behind 84 ether cells) for H rounds.  A round ends when the
head steps right onto the leftmost non-blank cell in A.  Reports outcomes
(done / halt / bad = decoded tape is not the next row / undef), and for the
halting rows the halting round minus the first time R110D63's event E
holds (d63fast).  dgen.py m n vals N H spec..."""
import sys
from collections import Counter
from d63 import ca_step
from d63fast import first_E
m, n, vals, N, H = int(sys.argv[1]), int(sys.argv[2]), [int(c) for c in sys.argv[3]], int(sys.argv[4]), int(sys.argv[5])
def table(spec):
    t = {}
    for q, part in enumerate(spec.split('_')):
        for s in range(n):
            a = part[3 * s:3 * s + 3]
            t[(q, s)] = 'undef' if a == '...' else None if a == '---' else (int(a[0]), 1 if a[1] == 'R' else -1, 'ABCDEFGH'.index(a[2]))
    return t
PAD = __import__('os').environ.get('PAD') == '1'
def run(T, row, R):
    """With PAD=1 the tape starts with one 1 (a 0 cell) left of the row."""
    if PAD: row = '0' + row
    tape = {i: (2 if c == '1' else 1) for i, c in enumerate(row)}
    h, q, r, ca, steps = 0, 0, 0, row.lstrip('0'), 0
    fuel = 6 * (len(row) + R) + 60
    lo = 0
    while True:
        s = tape.get(h, 0)
        a = T[(q, s)]
        if a is None: return 'halt', r
        if a == 'undef': return 'undef', r
        w, d, q2 = a
        tape[h] = w
        if w: lo = min(lo, h)
        prev = h
        h += d; q = q2; steps += 1
        if q == 0 and d == 1 and tape.get(prev, 0) == 0 and tape.get(h, 0) != 0:
            # leftmost non-blank?
            while lo < h and tape.get(lo, 0) == 0: lo += 1
            if lo == h:
                r += 1; steps = 0
                ca = ca_step(ca)
                hi = max(k for k, v in tape.items() if v)
                dec = ''.join(str(vals[tape.get(i, 0)]) for i in range(lo, hi + 1)).strip('0')
                if dec != ca: return 'bad', r
                if r == R: return 'done', r
        if steps > fuel: return 'bad', r
eth = '11111000100110' * 6
for spec in sys.argv[6:]:
    T = table(spec)
    for pre in ('', eth):
        c = Counter(); lag = Counter()
        for x in range(1 << (N - 1)):
            row = (pre + format(x * 2 + 1, '0%db' % N)).lstrip('0')
            out, r = run(T, row, H)
            c[out] += 1
            if out == 'halt':
                e = first_E(row, H + 2)
                lag[None if e is None else r - e] += 1
            elif out == 'done':
                e = first_E(row, H - 3)
                if e is not None: lag[('done but E at', e)] += 1
        print(spec, 'behind %d:' % len(pre), dict(c), '| halt round - E time:', dict(lag), flush=True)
