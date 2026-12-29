"""The (2, 8) Rule 110 base of rule110-ends.md section 2, no halt.

Symbols: 0 blank, 1..4 rest forms r(c, r) = 1 + 2c + r (cell value c, right
neighbour r), 5 w0, 6 w1 (written forms), 7 W (the wall, fixed).  States
A = 0, B = 1.  Pass (state = left neighbour's old value s):
(s, r(c, r)) = w(rule(s, c, r)) R c.  Walk home (state = right neighbour's
new value b): (b, w(v)) = r(v, b) L v.  Left end: (v, 0) = w(v) R A.
Wall: (s, W) = W L B.  Tape: a blank, then the padded row (pad 0) as rest
forms with W for the wall; head on the blank in A.  Checks the decoded row
against Rule 110 after every round (leading zeros stripped)."""
import itertools, sys
from r110sim import nxt, rule

def table():
    T = {}
    for s in (0, 1):
        for c in (0, 1):
            for r in (0, 1):
                T[(s, 1 + 2 * c + r)] = (5 + int(rule(s, c, r)), 1, c)
        for v in (0, 1):
            T[(s, 5 + v)] = (1 + 2 * v + s, -1, v)
        T[(s, 0)] = (5 + s, 1, 0)
        T[(s, 7)] = (7, -1, 1)
    return T

def spec(T):
    out = []
    for q in (0, 1):
        part = ''
        for a in range(8):
            w, d, q2 = T[(q, a)]
            part += '%d%s%s' % (w, 'R' if d == 1 else 'L', 'AB'[q2])
        out.append(part)
    return '_'.join(out)

def enc(x):
    y = [False] + list(x)
    t = [0]
    for i in range(len(y) - 1):
        t.append(1 + 2 * int(y[i]) + int(y[i + 1]))
    t.append(7)
    return t

def run(T, x, R):
    tape = {i: s for i, s in enumerate(enc(x))}
    h, q, row, k = 0, 0, list(x), 0
    steps = 0
    while k < R:
        s = tape.get(h, 0)
        w, d, q2 = T[(q, s)]
        turn = (s == 0)
        tape[h] = w; h += d; q = q2; steps += 1
        if turn and steps > 1:
            row = nxt(row); k += 1
            cells = [tape[i] for i in sorted(tape) if tape[i]]
            # the cell just written is the next pass's first: skip it
            vals = []
            for a in cells[1:]:
                if a == 7: vals.append(True)
                elif 1 <= a <= 4: vals.append(bool((a - 1) // 2))
                else: return 'bad form %d' % a
            if ''.join('1' if v else '0' for v in vals).lstrip('0') != ''.join('1' if v else '0' for v in row).lstrip('0'):
                return 'bad row at %d' % k
        if steps > 50 * (len(x) + R) ** 2: return 'fuel'
    return 'ok'

T = table()
print(spec(T))
N = int(sys.argv[1]) if len(sys.argv) > 1 else 12
from collections import Counter
c = Counter()
for n in range(3, N + 1):
    for bits in itertools.product([False, True], repeat=n - 1):
        c[run(T, list(bits) + [True], 30)] += 1
print(dict(c))
