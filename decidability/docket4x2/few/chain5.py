"""#5: chains of the pass map over gap lists. chain5.py MAX N. Few lane."""
import itertools, sys
from collections import Counter
from gaps5 import classify
def chain(gs, cap=40):
    out = [tuple(gs)]
    for _ in range(cap):
        r = classify(list(gs))
        if not isinstance(r, list):
            return out, r
        gs = r
        out.append(tuple(gs))
    return out, 'cap'
if __name__ == '__main__':
    mx, n = int(sys.argv[1]), int(sys.argv[2])
    best, ends = [], Counter()
    for k in range(0, n + 1):
        for gs in itertools.product(range(mx + 1), repeat=k):
            ch, end = chain(list(gs))
            ends[(len(ch) - 1, end)] += 1
            best.append((len(ch), end, ch))
    best.sort(key=lambda x: -x[0])
    for b in best[:15]:
        print(b[0] - 1, b[1], ' -> '.join(map(str, b[2])))
    print(sorted(ends.items()))
