"""#9: what the region >= P0 looks like along runs from B:X0[0] at P0."""
import itertools, sys
from collections import Counter
from visits import parse
tm = parse('---1LB_1LC0RD_0LC1LA_0RB1RD')
odd1 = Counter(); heads = Counter(); vis = Counter()
def run(w, steps=20000):
    tape = {-1 - i: int(c) for i, c in enumerate(w)}
    q, pos = 1, 0
    lo = -len(w) - 1
    for t in range(steps):
        # region >= 0
        ones = [k for k, v in tape.items() if v and k >= 0]
        for k in ones:
            odd1[k % 2] += 1
        if pos >= -1:
            heads[('ABCD'[q], pos % 2 if pos >= 0 else 'w', tape.get(pos, 0))] += 1
        x = tape.get(pos, 0)
        a = tm[q, x]
        if a is None:
            return 'halt'
        wr, d, nq = a
        tape[pos] = wr; pos += d; q = nq
        if q == 1 and tape.get(pos, 0) == 0 and not any(v for k, v in tape.items() if k > pos) and tape.get(pos - 1, 0) == 0 and t > 0:
            # E visit: region [0, pos) cells
            vis[tuple(tape.get(k, 0) for k in range(-1, pos))] += 1
        if q == 2 and pos < lo:
            return 'closed'
    return 'run'
c = Counter()
for L in range(1, 13):
    for bits in itertools.product('01', repeat=L):
        c[run('0' + ''.join(bits))] += 1
print(c); print('ones at offset parity', odd1); print(sorted(heads.items()))
print('region [-1,P) at E visits:', sorted(vis.items())[:20], len(vis))
