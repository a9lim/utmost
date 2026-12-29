"""#5: the pass map on gap lists (right word nearest first = 0^g1 1 0^g2 1 ...), and chains.
gaps5.py MAX N: every list of N gaps <= MAX. Few lane."""
import itertools, sys
from collections import Counter
from pass5 import onepass, gaps
def word(gs):
    return ''.join('0' * g + '1' for g in gs)
def classify(gs):
    o, nr, sh, t = onepass(word(gs) + '0000', 20000)
    if o != 'ret':
        return o
    return gaps(nr)
if __name__ == '__main__':
    mx, n = int(sys.argv[1]), int(sys.argv[2])
    rows = Counter()
    for gs in itertools.product(range(mx + 1), repeat=n):
        r = classify(list(gs))
        print(gs, '->', r)
