"""How run6 and eventD relate as CA events: for every row of N cells ending
in 1 (and behind ether), the first time each holds over T steps.
evrel.py N T"""
import sys, os
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'engine'))
from d63fast import step, E_at
def trail(x): return (~x & (x + 1)).bit_length() - 1
N, T = int(sys.argv[1]), int(sys.argv[2])
eth = int('11111000100110' * 6, 2)
for pre in (0, eth):
    c = Counter(); ex = []
    for v in range(1 << (N - 1)):
        x = (pre << N) | (2 * v + 1)
        a = b = None; t = 0; xs = x
        allr = []; alle = []
        for t in range(T):
            y = step(xs)
            if trail(xs) >= 6: allr.append(t)
            if E_at(xs, y): alle.append(t)
            xs = y
        key = ('r6 none' if not allr else 'r6'), ('E none' if not alle else 'E')
        if allr and alle: key = key + ('E - r6 first = %d' % (alle[0] - allr[0]),)
        # every run6 followed by E two steps later, and every E preceded by run6?
        if allr and alle:
            sr, se = set(allr), set(alle)
            key = key + ('all E = r6 + 2' if se == {t + 2 for t in sr if t + 2 < T} else 'not paired',)
        c[key] += 1
        if len(ex) < 3 and key[0] != key[1].replace('E', 'r6'): ex.append(bin(x))
    print('behind', 'ether' if pre else 'nothing', dict(c), ex[:3])
