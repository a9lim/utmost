import sys, collections
from tc import tails
for line in open('sides.txt'):
    spec, side = line.split()
    T, lent, ts = tails(spec, side, 3000, 30)
    c = collections.Counter(len(t) for t in ts)
    print(spec, side, 'lent', lent, ' '.join('%d:%d' % kv for kv in sorted(c.items())[:24]), flush=True)
