# longest crossing sequence (downward crossings of one boundary) during a single visit, over tails
from sim import *
import sys, os, collections
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from walkabs import table, mirror, left_forever
spec, side, D, R, N = sys.argv[1], sys.argv[2], eval(sys.argv[3]), set(eval(sys.argv[4])), int(sys.argv[5])
T, m = table(mirror(spec) if side == 'R' else spec)
lent = sorted({a[2] for a in T.values() if a and a[1] == 'L'})
lf = {q: left_forever(T, q) for q in range(m)}
def cs(q, word, steps=200000):
    tape = list(word) + [0]*64; pos = 0; cross = collections.Counter(); ext = len(word)
    for i in range(steps):
        if pos >= len(tape) - 2: return 'deep', max(cross.values() or [0])
        if pos >= ext and lf[q] and all(x == 0 for x in tape[pos:]): return 'E', max(cross.values() or [0])
        a = T[(q, tape[pos])]
        if a is None: return 'H', max(cross.values() or [0])
        tape[pos] = a[0]
        if a[0] and pos >= ext: ext = pos + 1
        if a[1] == 'L': cross[pos+1] += 1
        pos += 1 if a[1] == 'L' else -1; q = a[2]
        if pos < 0: return 'back', max(cross.values() or [0])
    return '?', max(cross.values() or [0])
for n in range(1, N+1):
    mx = collections.Counter()
    for u in wordsR(n, D, R):
        for q in lent:
            r, c = cs(q, u)
            mx[r] = max(mx[r], c)
    print(n, dict(mx))
