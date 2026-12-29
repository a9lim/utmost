"""Longest runs of CA 0 and CA 1 in the places a whole-configuration run
detector would sweep: the left front on zeros (single cell and random seeds,
by depth from the leftmost 1), the left front against ether, and the
neighbourhood of the wall. Prints, per region, the longest 0-run and 1-run
seen after a settling time.
Usage: python3 runs.py
"""
import random
def rule(a, b, c): return (110 >> (a * 4 + b * 2 + c)) & 1
def step(x):
    e = [0, 0] + x + [0, 0]
    y = [rule(e[i - 1], e[i], e[i + 1]) for i in range(1, len(e) - 1)]
    while y and y[0] == 0: y.pop(0)
    while y and y[-1] == 0: y.pop()
    return y
def maxrun(w, v):
    best = cur = 0
    for c in w:
        cur = cur + 1 if c == v else 0; best = max(best, cur)
    return best
E0 = [int(c) for c in "00010011011111"]
# 1. left front on zeros: depth windows [0, d) from the leftmost 1
rng = random.Random(1)
seeds = [[1]] + [[1] + [rng.randint(0, 1) for _ in range(28)] + [1] for _ in range(20)]
for d in (8, 16, 32, 64, 128):
    r0 = r1 = 0
    for s in seeds:
        x = s[:]
        for t in range(3000):
            x = step(x)
            if t > 1500:
                w = x[:d]; r0 = max(r0, maxrun(w, 0)); r1 = max(r1, maxrun(w, 1))
    print(f"front on zeros, depth {d:3d}: max 0-run {r0}, max 1-run {r1}")
# 2. left front against ether: ether strip, cut on the left at each phase
for d in (16, 64, 200):
    r0 = r1 = 0
    for cut in range(14):
        x = [E0[(i + cut) % 14] for i in range(700)]
        for t in range(600):
            x = step(x)
            if t > 100:
                w = x[:d]; r0 = max(r0, maxrun(w, 0)); r1 = max(r1, maxrun(w, 1))
    print(f"front against ether, depth {d:3d}: max 0-run {r0}, max 1-run {r1}")
# 3. the wall: last 40 cells of an ether strip, through A arrivals
r0 = r1 = 0; worst = None
for cut in range(14):
    x = [E0[(i + cut) % 14] for i in range(300)]
    while x[-1] == 0: x.pop()
    for t in range(2500):
        x = step(x)
        if t > 30:
            w = x[-40:]; a, b = maxrun(w, 0), maxrun(w, 1)
            if a > r0: r0, worst = a, (cut, t)
            r1 = max(r1, b)
print(f"wall region (40 cells): max 0-run {r0} (first at cut,t={worst}), max 1-run {r1}")
