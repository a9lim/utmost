"""Time patterns at the wall: the ether wall W's sequence of k-suffixes
(period 7) against every wall at t >= 3 outside P3.  For window length L,
lists the L-step sequences of k-suffixes that some wall shows and W never
does (these are what a marked, multi-round detector could look for)."""
import sys
N = 22
k, L = int(sys.argv[1]), int(sys.argv[2])
E = '00010011011111'
def step(x): return (x ^ (x << 1)) | (x & ~(x >> 1))
# W: ether cut at an odd phase, run to steady state
ws = set()
row = (E * 6)[:14 * 5 + 4]            # ends at phase 3 (cell value 1)
assert row[-1] == '1'
x = int(row, 2)
for _ in range(50): x = step(x)
seqW = []
for _ in range(14 + L):
    seqW.append(x & ((1 << k) - 1)); x = step(x)
Wwin = set(tuple(seqW[i:i + L]) for i in range(14))
print('W period-7 sequence of', k, '-suffixes:', [format(s, '0%db' % k) for s in seqW[:7]])
other = {}
for c in range(1 << (N - 1)):
    x = (c << 1) | 1
    for _ in range(3): x = step(x)
    seq = []
    for _ in range(L + 3):
        seq.append(x); x = step(x)
    # skip P3 walls (x_{b-1} cycling 011 over the window)
    xb1 = [(s >> 1) & 1 for s in seq]
    if any(all(xb1[i] == [0, 1, 1][(i + r) % 3] for i in range(len(xb1))) for r in range(3)):
        continue
    w = tuple(s & ((1 << k) - 1) for s in seq[:L])
    if w not in Wwin:
        other[w] = other.get(w, 0) + 1
print(f'{len(other)} {L}-step sequences of {k}-suffixes that W never shows; most common:')
for w, n in sorted(other.items(), key=lambda kv: -kv[1])[:12]:
    print(' ', ' '.join(format(s, '0%db' % k) for s in w), n)
