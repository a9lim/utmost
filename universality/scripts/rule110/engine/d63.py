"""R110D63, a (6, 3) table that runs Rule 110 on finite rows and halts on a
wall event, checked with its own simulator (nothing from detsearch).

  0LD1RA2RB_2RA2RA2RC_2LE2RA1RC_0RA1LD2LD_---1RE2RF_1LD0LE2LF

Symbols: 0 blank, 1 = cell 0, 2 = cell 1.  A row x_0..x_b (x_0 = x_b = 1)
starts as symbols on the tape with the head on x_0 in A.  A, B, C are
R110F's pass (A: x_{i-1} = 0, B: x_{i-2} x_{i-1} = 01, C: 11; each writes
the new value of cell i-1 at cell i, so the row moves right one cell a
round); D walks back.  The changes from R110F are at the right end:

  B0 = 2RA, A0 = 0LD   same turn as R110F's B0 = 2LD, one cell later.
  C0 = 2LE             the old row ends 11; E reads new_{b-1} = 1 - x_{b-2}.
  E1 = 1RE, E2 = 2RF, F0 = 1LD
                       new_{b-1} = 0 (old row ends 111): step right twice
                       and leave a pad cell (symbol 1, cell value 0) past
                       the end, so the next round's pass ends in A, whose
                       A0 turns without looking.
  E2 = 2RF, F2 = 2LF, F1 = 0LE, then E1 = 1RE, E0 = halt or E2 = 2RF, F0 = 1LD
                       new_{b-1} = 1 (old row ends 011): F walks left over
                       the run of 1s ending the new row, blanks the first
                       0, and E looks one further: 0 halts, 1 steps back
                       and F0 restores the blank as a 1.

So it halts in the round that turns row r into row r+1 exactly when
  (*) row r ends in 011, row r+1 ends in 001^k (k >= 2), and the round
      before was not padded (row r-1 did not end in 111 unpadded).
Every check below is against the CA computed here from F directly.
"""
import sys, random
from collections import Counter

def F(l, c, r): return (c & (1 - l)) | (c ^ r)
def ca_step(row):
    p = '00' + row + '00'
    s = ''.join(str(F(int(p[i - 1]), int(p[i]), int(p[i + 1]))) for i in range(1, len(p) - 1))
    return s.strip('0')

SPEC = '0LD1RA2RB_2RA2RA2RC_2LE2RA1RC_0RA1LD2LD_---1RE2RF_1LD0LE2LF'
def table(spec):
    t = {}
    for q, part in enumerate(spec.split('_')):
        for s in range(3):
            a = part[3 * s:3 * s + 3]
            t[(q, s)] = None if a == '---' else (int(a[0]), 1 if a[1] == 'R' else -1, 'ABCDEF'.index(a[2]))
    return t
T = table(SPEC)
VAL = (0, 0, 1)

def run(row, R, fuel_per_round=None):
    """Run the TM from row until it halts or finishes R rounds.  A round
    ends at D0 (D on a blank, the left-end turn).  Returns (outcome, round,
    rows) with outcome 'halt', 'done' or 'bad' (decoded tape != CA row)."""
    tape = {i: (2 if c == '1' else 1) for i, c in enumerate(row)}
    h, q, r = 0, 0, 0
    ca = row
    fuel = fuel_per_round or 4 * (len(row) + R) + 40
    steps = 0
    while True:
        s = tape.get(h, 0)
        a = T[(q, s)]
        if a is None:
            return 'halt', r, ca
        w, d, q2 = a
        tape[h] = w
        turn = (q == 3 and s == 0)
        h += d; q = q2; steps += 1
        if turn:
            r += 1; steps = 0
            ca = ca_step(ca)
            lo, hi = min(tape), max(tape)
            dec = ''.join(str(VAL[tape.get(i, 0)]) for i in range(lo, hi + 1)).strip('0')
            if dec != ca:
                return 'bad', r, ca
            if r == R:
                return 'done', r, ca
        if steps > fuel:
            return 'bad', r, ca

def star(row, R):
    """First round at which (*) holds, from the CA alone, or None."""
    rows = [row]
    for _ in range(R + 1): rows.append(ca_step(rows[-1]))
    padded = False
    for r in range(R + 1):
        a, b = rows[r], rows[r + 1]
        if not padded and len(a) >= 3 and a.endswith('011'):
            k = len(b) - len(b.rstrip('1'))
            rest = b[:len(b) - k]
            if k >= 2 and rest.endswith('00'):
                return r
        padded = (not padded) and a.endswith('111')
    return None

if __name__ == '__main__':
    N, H = int(sys.argv[1]), int(sys.argv[2])
    eth = '11111000100110' * 6
    for pre in ('', eth):
        c = Counter(); agree = 0; n = 0
        for x in range(1 << (N - 1)):
            row = (pre + format(x * 2 + 1, '0%db' % N)).lstrip('0')
            out, r, _ = run(row, H)
            c[out] += 1; n += 1
            sr = star(row, H - 1)
            agree += (out == 'halt' and sr == r) or (out == 'done' and sr is None)
        print('contexts of %d cells behind %d ether cells, %d rounds:' % (N, len(pre), H), dict(c), '| halt round == (*) round:', agree, 'of', n)
