import sys, random
from collections import Counter
from sim import *
spec = sys.argv[1]; T = parse(spec); esc = escapes(T, 4)
rng = random.Random(1)
def E(tape, pos):
    ks = [k for k, v in tape.items() if v]
    if not ks: return 0
    lo, hi = min(ks), max(ks)
    return sum(1 for i in range(lo, hi) if tape.get(i, 0) == tape.get(i + 1, 0))
inc = Counter(); tot = 0; examples = {}
for trial in range(3000):
    n = rng.randrange(4, 30)
    tape = {i: 1 for i in range(n) if rng.random() < 0.5}
    q = rng.randrange(4); pos = rng.randrange(n)
    e = E(tape, pos)
    for t in range(3000):
        s = tape.get(pos, 0); a = T[(q, s)]
        if a is None: break
        w, d, q2 = a
        before = (q, s, tape.get(pos - 1, 0), tape.get(pos + 1, 0))
        snap = fmt(q, tape, pos)
        if w: tape[pos] = w
        else: tape.pop(pos, None)
        pos += d; q = q2
        e2 = E(tape, pos)
        if e2 > e:
            key = (chr(65 + before[0]), before[1], e2 - e)
            inc[key] += 1
            examples.setdefault(key, snap)
        tot += 1
        e = e2
print(tot, 'steps')
for k, v in inc.most_common(20): print(k, v, examples[k])
