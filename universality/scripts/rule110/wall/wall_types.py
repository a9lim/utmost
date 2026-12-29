"""Classify the wall next to ether. Ether row tau cut so that its rightmost 1
is at bit w; key = (w - 4 tau) mod 14 is invariant under the ether lattice
((t, b) -> (t + 1, b + 4) preserves the ether). For each key: is the window
next to the wall periodic from the start, what is emitted, and a spacetime
picture of the boundary.
Usage: python wall_types.py [T] [show-key]"""
import sys
from r110 import Wall, bits, defects, ETHER
T = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
show = int(sys.argv[2]) if len(sys.argv) > 2 else None
W = T + 400
seen = {}
for tau in range(7):
    for w in range(14, 28):
        wl = Wall(W)
        row = wl.eth[tau]
        if not (row >> w) & 1:
            continue
        key = (w - 4 * tau) % 14
        if key in seen:
            continue
        wl.t = tau
        x = row & ~((1 << w) - 1)
        hist = []
        pic = []
        def hook(t, y):
            hist.append((y >> w) & ((1 << 60) - 1))
            if show == key and t - tau < 60:
                pic.append(bits(y, w - 2, w + 50))
        x = wl.run(x, T, hook)
        per = next(p for p in range(1, 500) if all(hist[-1-i] == hist[-1-i-p] for i in range(3*p)))
        k = len(hist) - 1 - per
        while k >= 0 and hist[k] == hist[k + per]:
            k -= 1
        d = defects(x, w, w + T)
        seen[key] = (tau, w, per, k + 2, [(a - w, b - w) for a, b in d if a - w > 3])
        if pic:
            print('key', key, 'tau', tau, 'w', w)
            for r in pic:
                print(r.replace('0', '.').replace('1', '#'))
for key in sorted(seen):
    tau, w, per, st, d = seen[key]
    print(f"key {key:2d} (row {tau}, bit {w}): period {per} from t={st}, far defects {d}")
