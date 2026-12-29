"""Ether facts used by the halting design: the 7 rows of Rule 110's ether,
their longest runs of 0 and of 1, and the set of short words they contain.
Usage: python3 ether.py
"""
def rule(a, b, c): return (110 >> (a * 4 + b * 2 + c)) & 1
def ring_step(x):
    n = len(x); return [rule(x[i - 1], x[i], x[(i + 1) % n]) for i in range(n)]
E0 = [int(c) for c in "00010011011111"]
rows = [E0]
for _ in range(7): rows.append(ring_step(rows[-1]))
assert rows[7] == E0, "ether should have period 7 on a 14-ring"
def runs(r, v):
    s = r * 3; best = cur = 0
    for c in s:
        cur = cur + 1 if c == v else 0; best = max(best, cur)
    return best
for t, r in enumerate(rows[:7]):
    print(t, ''.join(map(str, r)), 'max0', runs(r, 0), 'max1', runs(r, 1))
words = {k: sorted({''.join(map(str, (r * 3)[i:i + k])) for r in rows[:7] for i in range(14)}) for k in range(1, 9)}
for k in range(3, 9):
    print(k, len(words[k]), 'of', 2 ** k)
