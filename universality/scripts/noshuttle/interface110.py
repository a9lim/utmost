"""Ether exposed to an all-zero left background: where does the disturbance go?

Config at t = 0: zeros on the left, then ETHER repeated for many periods,
then (far away) the ether keeps going (we simulate a long periodic stretch
and only look well inside it). The reference is pure periodic ether. We
report, over time, the rightmost cell where the config differs from the
reference (the disturbance front) and the leftmost 1 (the edge).
Also tries a few random seeds placed between the zeros and the ether.

Usage: python interface110.py [T] [cut-phase]
"""
import sys, random
def F(a,b,c): return (110 >> (a*4+b*2+c)) & 1
ETHER=[0,0,0,1,0,0,1,1,0,1,1,1,1,1]
def run(prefix, phase, T):
    P = 14 * 200
    base = (ETHER * 210)[phase:phase+P]
    off = len(prefix) + T + 5          # room on the left for growth
    x = [0]*off + prefix + base + [0]*0
    n = len(x)
    # reference: the same ether continued periodically to the left (cyclic array)
    start = off + len(prefix)
    ref = [ (ETHER*1000)[(phase + (i - start)) % 14] for i in range(n) ]
    out = []
    for t in range(1, T+1):
        # periodic ether on the far right is cut: stop looking within T of the right end
        x = [F(x[i-1] if i>0 else 0, x[i], x[i+1] if i+1<n else 0) for i in range(n)]
        ref = [F(ref[i-1], ref[i], ref[(i+1) % n]) for i in range(n)]
        if t % (T//8) == 0:
            lim = n - t - 2   # cells not yet reached by the right cut's disturbance
            front = max((i for i in range(off + len(prefix), lim) if x[i] != ref[i]), default=None)
            edge = next(i for i in range(n) if x[i])
            out.append((t, edge - off, None if front is None else front - off - len(prefix)))
    return out
T = int(sys.argv[1]) if len(sys.argv)>1 else 800
for phase in range(0,14,2):
    print('bare ether, phase', phase, run([], phase, T))
rng = random.Random(3)
for k in range(3):
    seed = [rng.randint(0,1) for _ in range(20)]
    print('seed', k, run(seed, 0, T))
