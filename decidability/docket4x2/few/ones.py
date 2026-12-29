import sys, itertools
from visits import parse, chain, rl
m, st, side, ln = sys.argv[1], ord(sys.argv[2]) - 65, sys.argv[3], int(sys.argv[4])
pre = sys.argv[5] if len(sys.argv) > 5 else ''
tm = parse(m)
from collections import Counter
d = Counter()
bad = []
for bits in itertools.product('01', repeat=ln):
    w = pre + ''.join(bits)
    out, r, t = chain(tm, st, side, w, 20000)
    for a, b in zip(out, out[1:]):
        d[b.count('1') - a.count('1')] += 1
        if b.count('1') >= a.count('1') and len(bad) < 10: bad.append((a, b))
print(sorted(d.items()))
for a, b in bad: print(rl(a), '->', rl(b))
