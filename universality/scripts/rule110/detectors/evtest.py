"""Test a sweep table's halting round against a named CA event, padded tape
(one 0 cell left of the row), every row of N cells ending in 1 (leading
zeros kept) and every such row behind 84 ether cells, R rounds.
evtest.py vals N R event spec...   events: eventD, run6 (row ends with six
or more 1s), g3 (ends 101, trailing run of next row = 1 mod 3), g5, g1."""
import sys
from collections import Counter
sys.path.insert(0, __import__('os').path.dirname(__file__))
from d36check import nxt, eventD
from evcmp import table, run
def trail(y):
    k = 0
    while k < len(y) and y[-1 - k] == 1: k += 1
    return k
EV = {
    'eventD': eventD,
    'run6': lambda x: trail(x) >= 6,
    'g3': lambda x: x[-3:] == [1, 0, 1] and trail(nxt(x)) % 3 == 1,
    'g5': lambda x: trail(x) >= 4 and trail(x) % 2 == 0,
}
if __name__ == '__main__':
    vals = [int(c) for c in sys.argv[1]]; N, R, ev = int(sys.argv[2]), int(sys.argv[3]), EV[sys.argv[4]]
    for spec in sys.argv[5:]:
        T = table(spec, len(vals))
        for pre in ([], [int(c) for c in '11111000100110' * 6]):
            c = Counter()
            for v in range(1 << (N - 1)):
                x = pre + [int(b) for b in format(2 * v + 1, '0%db' % N)]
                if len(x) < 3: continue
                e, y = None, x
                for k in range(R):
                    if ev(y): e = k; break
                    y = nxt(y)
                out, k = run(T, x, R, vals, True)
                if out == 'halt': c['=E' if e == k else 'halt, E at %s' % e] += 1
                elif out == 'done': c['done, no E' if e is None else 'done, E at %d' % e] += 1
                else: c[out] += 1
            print(spec, 'behind', len(pre), dict(sorted(c.items(), key=lambda kv: -kv[1])[:8]), flush=True)
