"""R110D122: Rule 110 at (12, 2), halting on R110.eventD.

Code: a cell is two tape cells, a marker `1` then its value (`1 b`); the
row has a pad cell (value 0) on its left, as in R110D63, so the tape is
`1 0 1 x_0 1 x_1 ... 1 x_{n-1}` on a blank tape, head on the pad's marker
in A.

    A = M_a  marker, last cell 0         B = V_a  value, last cell 0
    E = M_b  marker, last two 0 1        C = V_b  value, last two 0 1
    F = M_c  marker, last two 1 1        D = V_c  value, last two 1 1
    G = M_c' marker, last three 0 1 1 (entered only from C1)
    H  writes the new wall's value after G0 (H0), or skips a marker (H1)
    I  walks left over the 1-run of the new row
    J  reads the cell two to the left of the 0 that ends the run
    K, L  walk home over `1 b` pairs; turn at `0 0`

python3 d122.py [N] [R]: every valid row of up to N cells, R rounds, and
every row of N cells behind 84 ether cells.
"""
import sys
import itertools
from r110sim import check, eventD, nxt

SPEC = '1LK1RB_0RA1RE_1RA1RG_1RA0RF_1RA1RC_1RA1RD_1RH1RD_1LI1LJ_0LH1LI_---1LK_0LL1LK_0RB1LK'


def enc(x):
    t = [1, 0]
    for b in x:
        t += [1, 1 if b else 0]
    return t


def dec(tape):
    if tape.get(0) != 1 or tape.get(1) != 0:
        return ('pad broken',)
    row = []
    i = 2
    while tape.get(i, 0) == 1:
        row.append(tape.get(i + 1, 0) == 1)
        i += 2
    # nothing past the row but blanks
    if any(v for j, v in tape.items() if j >= i or j < 0):
        return ('junk',)
    return row


TURNS = {(11, 0)}  # L0 = 0RB, the turn at the left end

if __name__ == '__main__':
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    R = int(sys.argv[2]) if len(sys.argv) > 2 else 40
    from collections import Counter
    c = Counter()
    used = set()
    bad = []
    for n in range(3, N + 1):
        for bits in itertools.product([False, True], repeat=n - 1):
            x = list(bits) + [True]
            r = check(SPEC, 2, enc, dec, TURNS, x, R, used=used)
            c[r[0]] += 1
            if r[0] == 'bad':
                bad.append((x, r))
    eth = [c == '1' for c in '11111000100110' * 6]
    for bits in itertools.product([False, True], repeat=N - 1):
        x = eth + list(bits) + [True]
        r = check(SPEC, 2, enc, dec, TURNS, x, R, used=used)
        c['eth-' + r[0]] += 1
        if r[0] == 'bad':
            bad.append((x, r))
    print(dict(c))
    print('entries read:', len(used), 'of 24; unread:',
          sorted(set((q, s) for q in range(12) for s in range(2)) - used))
    for b in bad[:10]:
        print(''.join('1' if v else '0' for v in b[0]), b[1])
