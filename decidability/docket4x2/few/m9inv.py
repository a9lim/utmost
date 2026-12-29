"""#9 ---1LB_1LC0RD_0LC1LA_0RB1RD from B:X0[0]: test (a) C-turns (B1 steps entered from A, i.e. B
reading 1 after moving left) happen left of the start head position P0, (b) cells at >= P0 never
hold two adjacent 1s, (c) lex order (from the left) of the tape falls at each C-turn."""
import random, itertools, sys
sys.path.insert(0, '.')
from visits import parse
tm = parse('---1LB_1LC0RD_0LC1LA_0RB1RD')
def check(w, steps=20000):
    tape = {}
    for i, c in enumerate(w):  # nearest first, left of head
        tape[-1 - i] = int(c)
    tape[-1] = 0
    q, pos, P0 = 1, 0, 0
    lo = -len(w) - 1
    last_dir = 0
    prev = None
    turns = 0
    for t in range(steps):
        x = tape.get(pos, 0)
        a = tm[q, x]
        if a is None:
            return 'halt', turns
        wr, d, nq = a
        # C-turn: B (q=1) reading 1 having arrived moving left
        if q == 1 and x == 1 and last_dir == -1:
            turns += 1
            if pos >= P0:
                return 'turn-right-of-P0', (w, t, pos)
            hi = max([k for k, v in tape.items() if v] + [pos])
            cur = tuple((0 if k == pos else tape.get(k, 0)) for k in range(lo, hi + 3))
            if prev is not None:
                m = max(len(cur), len(prev))
                a1 = cur + (0,) * (m - len(cur)); b1 = prev + (0,) * (m - len(prev))
                if not a1 < b1:
                    return 'lex-not-falling', (w, t)
            prev = cur
        tape[pos] = wr
        if wr == 1 and pos >= P0 and (tape.get(pos - 1, 0) == 1 and pos - 1 >= P0 or tape.get(pos + 1, 0) == 1):
            return 'adjacent-ones', (w, t, pos)
        last_dir = d
        pos += d
        q = nq
        if q == 2 and pos < lo and tape.get(pos, 0) == 0:
            return 'closed', turns
    return 'run', turns
from collections import Counter
c = Counter(); bad = []
for L in range(1, 15):
    for bits in itertools.product('01', repeat=L):
        w = '0' + ''.join(bits)
        r, info = check(w)
        c[r] += 1
        if r not in ('halt', 'closed', 'run') and len(bad) < 5:
            bad.append((r, info))
print(c); print(bad)
