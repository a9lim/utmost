"""Two wall classes. Claim: for t >= 3 the wall's 5-suffix is 01111 at t
only if it was 01111 at t-3, so the class "shows 01111" (call it P3) can be
left but never entered, and a wall outside it shows only the 4-suffixes
0001 0011 0111 1101 1111 (those of the ether wall).
 (1) Exhaustive: the 5-suffix at t = 3 depends on the last 8 cells at t = 0,
     so checking every 8-cell context (and longer, as a cross-check) proves
     the claim for every configuration and every t >= 3.
 (2) Random seeds for many steps (bitset simulation): entries into P3 after
     t = 2, the 4-suffixes outside P3, and how long seeds started in P3 stay.
Bit j of an integer is the cell j places left of the wall (bit 0 = wall).
Usage: python3 classes.py
"""
import random
from itertools import product
def step(x): return (x & ~(x >> 1)) | (x ^ (x << 1))   # Rule 110: (c & ~l) | (c ^ r)
def suf(x, k): return format(x & ((1 << k) - 1), f'0{k}b')
for N in (8, 10, 12):
    tot = bad = 0
    for w in range(1 << (N - 1)):
        x = (w << 1) | 1
        if suf(step(step(step(x))), 5) == '01111':
            tot += 1; bad += suf(x, 5) != '01111'
    print(f"(1) all {N}-cell contexts: {tot} reach 01111 at t=3, {bad} without 01111 at t=0")
rng = random.Random(7); entries = 0; four = set(); life = []
for s in range(300):
    n = rng.randint(5, 80)
    x = (rng.getrandbits(n) | (1 << n)) | 1
    if s % 2: x = (x & ~0b11111) | 0b01111
    last = 0 if suf(x, 5) == '01111' else None
    for t in range(1, 3000):
        x = step(x)
        if suf(x, 5) == '01111':
            if t > 2 and (last is None or t - last != 3): entries += 1
            last = t
        elif last is None or t - last > 3: four.add(suf(x, 4))
    if s % 2: life.append(last)
print(f"(2) entries into P3 after t=2: {entries}; 4-suffixes outside P3: {sorted(four)}")
life.sort(); print(f"    seeds started in P3, last step in P3: min {life[0]}, median {life[len(life)//2]}, max {life[-1]}")
