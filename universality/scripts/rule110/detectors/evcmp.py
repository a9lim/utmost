"""Compare sweep tables' halting rounds with R110.eventD.  For each table
(3 states, 6 symbols, values VALS), every row of N cells ending in 1 behind
`pre` (none, or 84 ether cells), with or without the pad, R rounds: the
round it halts in (a round ends at an A0 turn; a mis-simulation is 'bad')
against the first eventD round.  evcmp.py vals N R pad pre spec..."""
import sys
from collections import Counter
sys.path.insert(0, __import__('os').path.dirname(__file__))
from d36check import nxt, eventD
def table(spec, n):
    t = {}
    for q, part in enumerate(spec.split('_')):
        for s in range(n):
            a = part[3 * s:3 * s + 3]
            t[(q, s)] = 'U' if a == '...' else None if a == '---' else (int(a[0]), 1 if a[1] == 'R' else -1, 'ABCDEFGH'.index(a[2]))
    return t
def run(T, x, R, vals, pad):
    row = ([0] if pad else []) + x
    tape = {i: (2 if c else 1) for i, c in enumerate(row)}
    h, q, k, cur, fuel = 0, 0, 0, x, 0
    while True:
        s = tape.get(h, 0)
        a = T[(q, s)]
        if a is None: return 'halt', k
        if a == 'U': return 'undef', k
        w, d, q2 = a
        turn = (q == 0 and s == 0 and d == 1)
        tape[h] = w; h += d; q = q2; fuel += 1
        if fuel > 12 * (len(row) + k + 5) ** 2: return 'fuel', k
        if turn and tape.get(h, 0) in (1, 2):
            cur = nxt(cur); k += 1
            lo = min(i for i, v in tape.items() if v); hi = max(i for i, v in tape.items() if v)
            dec = [vals[tape.get(i, 0)] for i in range(lo, hi + 1)]
            want = ([0] if pad else []) + cur
            while want and want[0] == 0 and dec and dec[0] == 0 and len(dec) > len(want): dec = dec[1:]
            # compare up to leading zeros
            dd = dec[:]; ww = want[:]
            while dd and dd[0] == 0: dd = dd[1:]
            while ww and ww[0] == 0: ww = ww[1:]
            if dd != ww or lo != h or any(tape.get(i, 0) not in (1, 2) for i in range(lo, hi + 1)):
                for _ in range(3):
                    a = T[(q, tape.get(h, 0))]
                    if a is None or a == 'U': break
                    tape[h] = a[0]; h += a[1]; q = a[2]
                if T[(q, tape.get(h, 0))] is None: return 'halt', k - 1
                return 'bad', k
            if k == R: return 'done', k
if __name__ == '__main__':
    vals = [int(c) for c in sys.argv[1]]; N, R, pad = int(sys.argv[2]), int(sys.argv[3]), sys.argv[4] == '1'
    pre = [int(c) for c in ('11111000100110' * 6 if sys.argv[5] == 'eth' else '')]
    for spec in sys.argv[6:]:
        T = table(spec, len(vals))
        c = Counter()
        for v in range(1 << (N - 1)):
            x = pre + [int(b) for b in format(2 * v + 1, '0%db' % N)]
            if not pre:
                while x and x[0] == 0: x = x[1:]
            if len(x) < 3: continue
            e, y = None, x
            for k in range(R):
                if eventD(y): e = k; break
                y = nxt(y)
            out, k = run(T, x, R, vals, pad)
            if out == 'halt': c['=E' if e == k else ('before E' if e is None or k < e else 'after E')] += 1
            elif out == 'done': c['done, no E' if e is None else 'done, missed E'] += 1
            else: c[out] += 1
        print(spec, dict(c), flush=True)
