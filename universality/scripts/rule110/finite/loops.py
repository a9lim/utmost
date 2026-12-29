"""Look for loops u ->+ s u t in a clean-collision SRS (srs.py output).

A loop is a type-level infinite derivation: the word u comes back with
context on both sides, so u ->+ s u t ->+ s s' u t' t ...  Breadth-first
from every word of length <= K over the letters (optionally restricted),
words up to length L, depth D.  A loop is a candidate refutation only:
the real system picks one class per collision by phase and fires the
collisions in time order, so a loop still has to be realised in the
simulator.

python3 -I loops.py FILE.srs K L D [letters,...]
"""
import itertools
import sys
from collections import defaultdict

src, K, L, D = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
rules = defaultdict(set)
for line in open(src):
    if '->' not in line:
        continue
    l, r = line.split('->')
    l = l.split()
    rules[(l[0], l[1])].add(tuple(r.split()))
letters = sorted({a for k in rules for a in k} | {a for v in rules.values() for p in v for a in p})
if len(sys.argv) > 5:
    keep = set(sys.argv[5].split(','))
    letters = [a for a in letters if a in keep]
    rules = {k: {p for p in v if set(p) <= keep | {'W'}} for k, v in rules.items() if set(k) <= keep | {'W'}}
print(len(letters), 'letters', sum(len(v) for v in rules.values()), 'rules', flush=True)


def succ(w):
    for i in range(len(w) - 1):
        for p in rules.get((w[i], w[i + 1]), ()):
            yield w[:i] + p + w[i + 2:]


def contains(w, u):
    n = len(u)
    return any(w[i:i + n] == u for i in range(len(w) - n + 1))


found = 0
for k in range(2, K + 1):
    for u in itertools.product(letters, repeat=k):
        if not any((u[i], u[i + 1]) in rules for i in range(k - 1)):
            continue
        frontier, seen = [u], {u: None}
        for d in range(D):
            nxt = []
            for w in frontier:
                for v in succ(w):
                    if len(v) > L:
                        continue
                    # Checked before `seen`: a pure cycle u ->+ u returns to
                    # a word already seen (u itself), and is a loop too.
                    if contains(v, u):
                        print('LOOP', ' '.join(u), '=>', ' '.join(v), 'depth', d + 1, flush=True)
                        path, q = [v], w
                        while q is not None:
                            path.append(q)
                            q = seen[q]
                        for q in reversed(path):
                            print('     ', ' '.join(q))
                        found += 1
                        break
                    if v in seen:
                        continue
                    seen[v] = w
                    nxt.append(v)
            frontier = nxt
            if not frontier:
                break
print('loops found:', found)
