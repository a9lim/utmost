"""Independent check of the halt lane's wall facts used by the P3 theorem:
every wall at t >= 3 that does not end 1 0 1 within the next H steps has
x_{b-1} running (0 1 1) (P3) throughout those steps.  Exhaustive over all
N-cell contexts ending in 1 (bit 0 = wall cell); after 3 + H steps the
last N - 3 - H cells are exact."""
import sys
N, H = int(sys.argv[1]), int(sys.argv[2])
assert N - 3 - H >= 3
def step(x):
    return (x ^ (x << 1)) | (x & ~(x >> 1))     # zeros right of bit 0
bad = 0; p3 = 0; total = 0
for c in range(1 << (N - 1)):
    x = (c << 1) | 1
    for _ in range(3):
        x = step(x)
    seq = []
    got101 = False
    for h in range(H):
        if x & 7 == 0b101:
            got101 = True; break
        seq.append((x >> 1) & 1)
        x = step(x)
    total += 1
    if not got101:
        s = ''.join(map(str, seq))
        if any(s[i:] .startswith(p) for i in range(1) for p in ()) : pass
        # is it (011)-cycling?
        ok = all(seq[i] == [0, 1, 1][(i + k) % 3] for i in range(len(seq))) if False else None
        cyc = any(all(seq[i] == [0, 1, 1][(i + k) % 3] for i in range(len(seq))) for k in range(3))
        if cyc:
            p3 += 1
        else:
            bad += 1
            if bad < 5:
                print('counterexample context', format(c, 'b'), seq)
print(f'N={N} H={H}: contexts {total}, no 101 within {H} steps: P3-cycling {p3}, other {bad}')
