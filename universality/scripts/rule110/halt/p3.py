"""What a wall needs to stay in P3. The 5-suffix at time t depends on the
last 5 + t cells at time 0, so a context of L cells decides P3 membership up
to t = L - 5. Counts the L-cell contexts that show 01111 at every
t = 0, 3, ..., <= L - 5, and prints them for small counts.
Usage: python3 p3.py [Lmax]
"""
import sys
def step(x): return (x & ~(x >> 1)) | (x ^ (x << 1))
def suf(x, k): return x & ((1 << k) - 1)
Lmax = int(sys.argv[1]) if len(sys.argv) > 1 else 22
live = [0b01111]                       # contexts of length 5 (bit 0 = wall)
for L in range(6, Lmax + 1):
    nxt = []
    for c in live:
        for b in (0, 1):
            x = c | (b << (L - 1))
            y = x; ok = True
            for t in range(1, L - 4):
                y = step(y)
                if t % 3 == 0 and suf(y, 5) != 0b01111: ok = False; break
            if ok: nxt.append(x)
    live = nxt
    shown = ' '.join(format(x, f'0{L}b') for x in live[:4])
    print(f"L={L:2d}: {len(live)} contexts" + (f": {shown}" if len(live) <= 4 else ''))
