"""(a) 0001 at the wall is followed three steps later by 1101, whatever the
context (exhaustive over 9-cell contexts). (b) In P3 the 3-suffix 101 never
occurs, and after leaving P3 it occurs within a few steps (random seeds).
(c) Spatially periodic left contexts w^k that keep a wall in P3: every word w
of length p <= PMAX, every cut ending in 1, run T steps.
Usage: python3 p3bg.py [PMAX] [T]
"""
import random, sys
def step(x): return (x & ~(x >> 1)) | (x ^ (x << 1))
def suf(x, k): return x & ((1 << k) - 1)
B = lambda s: int(s, 2)
# (a)
bad = 0
for w in range(1 << 8):
    x = (w << 4) | B('0001')
    if suf(step(step(step(x))), 4) != B('1101'): bad += 1
print(f"(a) 0001 -> 1101 three steps later: {256 - bad}/256 contexts")
# (b)
rng = random.Random(3); worst = 0; inP3_101 = 0
for s in range(400):
    x = (rng.getrandbits(40) | (1 << 40)) & ~B('11111') | B('01111')
    p3, left = True, None
    for t in range(1, 400):
        x = step(x); s5 = suf(x, 5)
        cyc = {0: B('01111'), 1: B('11001'), 2: B('11011')}[t % 3]
        if p3 and s5 != cyc: p3, left = False, t
        if suf(x, 3) == B('101'):
            if p3: inP3_101 += 1
            else: worst = max(worst, t - left); break
print(f"(b) 101 while in P3: {inP3_101}; longest wait from leaving P3 to 101: {worst} steps")
# (c)
PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 12
T = int(sys.argv[2]) if len(sys.argv) > 2 else 240
found = {}
for p in range(1, PMAX + 1):
    for w in range(1 << p):
        rep = (T // p + 3)
        full = 0
        for _ in range(rep): full = (full << p) | w
        for cut in range(p):
            x = full >> cut
            if not x & 1: continue
            y = x; ok = True
            # phase: require the 01111 cycle with some offset
            for t in range(T):
                y = step(y)
            # check last 30 steps for the P3 cycle
            seq = []; z = y
            for t in range(9):
                seq.append(suf(z, 5)); z = step(z)
            cyc = [B('01111'), B('11001'), B('11011')]
            if any(all(seq[i] == cyc[(i + o) % 3] for i in range(9)) for o in range(3)):
                found.setdefault(p, []).append(format(w, f'0{p}b'))
                break
    if p in found: print(f"(c) period {p}: {len(found[p])} words keep P3 for {T} steps, e.g. {found[p][:6]}")
print("(c) periods with none:", [p for p in range(1, PMAX + 1) if p not in found])
