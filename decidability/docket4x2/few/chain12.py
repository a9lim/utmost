"""#12: iterate the pass map from gap lists (1, ...) and report the longest chains and which
second gaps returns have. Few lane."""
import itertools, sys
from collections import Counter
from gaps12 import classify
def chain(gs, cap=12):
    out = [tuple(gs)]
    for _ in range(cap):
        if len(gs) >= 2 and gs[0] == 1 and gs[1] == 2:
            return out, 'glider'
        r = classify(gs)
        if not isinstance(r, list):
            return out, r
        gs = r
        out.append(tuple(gs))
    return out, 'cap'
if __name__ == '__main__':
    mx, n = int(sys.argv[1]), int(sys.argv[2])
    first = sys.argv[3] if len(sys.argv) > 3 else 'any'
    best = []
    sec = Counter()
    for k in range(1, n + 1):
        for gs in itertools.product(range(mx + 1), repeat=k):
            if gs[0] == 0: continue
            if first == '1' and gs[0] != 1: continue
            ch, end = chain(list(gs))
            for a, b in zip(ch, ch[1:]):
                sec[(a[0] == 1 and len(a) > 1 and a[1] % 2, b[1] if len(b) > 1 else None)] += 1
            best.append((len(ch), end, ch))
    best.sort(key=lambda x: -x[0])
    for b in best[:12]:
        print(b[0], b[1], ' -> '.join(map(str, b[2])))
    print(Counter((b[0], b[1]) for b in best))
