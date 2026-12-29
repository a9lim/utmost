"""What does Rule 110's left edge make on an all-zero left background?

The leftmost 1 moves left one cell per step (F(0,0,1) = 1), and the cell at
offset o from it at t+1 depends only on offsets o-2, o-1, o at t, so the edge
region is a triangular autonomous system. This probe runs random seeds and
reports, for the window of offsets [0, W) in the edge's frame, the eventual
temporal period, and whether the window is ether.

Usage: python edge110.py [seeds] [seedlen] [steps] [W]
"""
import random, sys

def F(a, b, c):
    return (110 >> (a * 4 + b * 2 + c)) & 1

def step(cells):
    # cells: list, with implicit zeros on both sides; returns new list one
    # cell longer on the left (left edge always grows) and same on the right.
    n = len(cells)
    ext = [0, 0] + cells + [0, 0]
    out = [F(ext[i - 1], ext[i], ext[i + 1]) for i in range(1, n + 3)]
    # out[0] is position -1, out[n+1] is position n (right of old end)
    while out and out[0] == 0:
        out.pop(0)
    while out and out[-1] == 0:
        out.pop()
    return out

ETHER = [0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1]

def is_ether(w):
    # w is ether if it is a factor of ETHER repeated
    s = ''.join(map(str, ETHER * (len(w) // 14 + 3)))
    return ''.join(map(str, w)) in s

def main():
    seeds = int(sys.argv[1]) if len(sys.argv) > 1 else 50
    L = int(sys.argv[2]) if len(sys.argv) > 2 else 30
    T = int(sys.argv[3]) if len(sys.argv) > 3 else 3000
    W = int(sys.argv[4]) if len(sys.argv) > 4 else 120
    rng = random.Random(1)
    summary = {}
    for s in range(seeds):
        cells = [1] + [rng.randint(0, 1) for _ in range(L - 1)]
        hist = []
        for t in range(T):
            cells = step(cells)
            if t >= T - 200:
                hist.append(tuple(cells[:W]))
        # temporal period of the edge window over the last 200 steps
        per = None
        for p in range(1, 100):
            if all(hist[i] == hist[i + p] for i in range(len(hist) - p)):
                per = p
                break
        # does the window, past a short boundary layer, look like ether?
        w = list(hist[-1])
        eth_from = next((k for k in range(W - 28) if is_ether(w[k:])), None)
        key = (per, eth_from)
        summary[key] = summary.get(key, 0) + 1
        if s < 5:
            print('seed', s, 'period', per, 'ether from offset', eth_from,
                  ''.join(map(str, w[:60])))
    print('(period, ether-from-offset) -> count:', sorted(summary.items(), key=str))

if __name__ == '__main__':
    main()
