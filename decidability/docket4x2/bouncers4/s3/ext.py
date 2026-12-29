import itertools, sys, random
from frec import F, strip
from ties import vcase
from orbit import split
from collections import Counter

def orbitV(V, cap=500):
    seq = [V]
    while len(seq) < cap:
        if V == [1, 1, 1]: return seq, 'clean'
        kind, V2 = vcase(V)
        if V2 is None: return seq, kind
        k, V = split(V2)
        seq.append(V)
    return seq, 'cap'

if __name__ == '__main__':
    N = int(sys.argv[1]); c = Counter(); worst = Counter()
    for n in range(N + 1):
        for bits in itertools.product([0, 1], repeat=n):
            V = [1, 1, 1] + list(bits)
            if strip(V) != V: continue
            seq, end = orbitV(V)
            exts = [len(b) - len(a) + 1 for a, b in zip(seq, seq[1:])]
            c[end] += 1
            tot = sum(exts)
            worst[len(V)] = max(worst[len(V)], len(seq) - 1)
            c[('totext', tot)] += 1
            if tot >= 3 and c[('shown', tot)] < 3:
                c[('shown', tot)] += 1
                print(tot, [''.join(map(str, v)) for v in seq], end)
    for k in sorted(c, key=str): print(k, c[k])
    print(sorted(worst.items()))
