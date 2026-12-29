"""The right wall's suffix over time. A strip of ether of length L, cut at
each phase on the right (ending at a 1) and against zeros on the left, is run
on zeros; the last K cells ending at the wall are recorded each step. Reports
the wall's period before the first A glider from the left edge arrives, the
set of K-suffixes seen, and what changes after arrivals.
Usage: python3 wall.py [L] [T] [K]
"""
import sys
def rule(a, b, c): return (110 >> (a * 4 + b * 2 + c)) & 1
def step(x):
    e = [0, 0] + x + [0, 0]
    return [rule(e[i - 1], e[i], e[i + 1]) for i in range(1, len(e) - 1)]
E0 = [int(c) for c in "00010011011111"]
L = int(sys.argv[1]) if len(sys.argv) > 1 else 280
T = int(sys.argv[2]) if len(sys.argv) > 2 else 1500
K = int(sys.argv[3]) if len(sys.argv) > 3 else 6
def period(seq, start):
    for p in range(1, 200):
        if all(seq[i] == seq[i + p] for i in range(start, len(seq) - p)): return p
    return None
for cut in range(14):
    x = [E0[(i + cut) % 14] for i in range(L)]
    while x[-1] == 0: x.pop()
    b = len(x) - 1          # wall index stays fixed: no growth on the right
    sufs = []; lead = 0     # x grows by one on the left each step
    for t in range(T):
        sufs.append(''.join(map(str, x[len(x) - K:])))
        x = step(x)
        while x and x[-1] == 0: x.pop()
        assert len(x) == b + 2 + t, "wall moved"
    # first window: steps 20..300 (before A gliders, which need ~L/(2/3) steps)
    early = sufs[20:300]
    p0 = period(sufs[:300], 20)
    seen0 = sorted(set(early))
    # find first deviation from the early period
    dev = next((t for t in range(300, T) if sufs[t] != sufs[t - p0]), None) if p0 else None
    late = sufs[T - 300:]
    p1 = period(sufs, T - 300)
    print(f"cut {cut:2d}: early period {p0}, {len(seen0)} suffixes; first change t={dev}; late period {p1}, "
          f"late new suffixes {sorted(set(late) - set(early))[:6]}")
