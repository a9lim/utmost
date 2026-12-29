"""Which suffixes a wall can show. A suffix is the last k cells ending at the
rightmost 1 (the wall), with zeros to its right. For each k, the suffixes
reachable after one step from any (k+1)-suffix, and the ones the settled
ether wall shows; prints the possible-but-not-ether ones and, for each, the
(k+1)-suffixes one step earlier that make it.
Usage: python3 suffix.py [K]
"""
import sys
from itertools import product
def rule(a, b, c): return (110 >> (a * 4 + b * 2 + c)) & 1
def next_suffix(w):  # w: tuple, last cell is the wall (1); returns the next k-1 cells' suffix
    e = list(w) + [0]
    return tuple(rule(e[i - 1], e[i], e[i + 1]) for i in range(1, len(w)))
ETHER_WALL6 = ['000111', '001101', '010011', '011111', '110001', '110111', '111101']
K = int(sys.argv[1]) if len(sys.argv) > 1 else 5
for k in range(3, K + 1):
    pre = {}
    for w in product((0, 1), repeat=k):
        if w[-1] != 1: continue
        s = next_suffix(w)        # length k-1? next_suffix drops the first cell
        pre.setdefault(s, []).append(''.join(map(str, w)))
    possible = {''.join(map(str, s)) for s in pre}
    allk = {''.join(map(str, w)) + '1' for w in product((0, 1), repeat=k - 2)}
    ether = {s[-(k - 1):] for s in ETHER_WALL6}
    print(f"length {k-1}: {len(possible)} possible of {len(allk)}; impossible {sorted(allk - possible)}; "
          f"ether wall shows {len(ether)}; possible-not-ether:")
    for s in sorted(possible - ether):
        print('   ', s, '<-', sorted(pre[tuple(int(c) for c in s)]))
