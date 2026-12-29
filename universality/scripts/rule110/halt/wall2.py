"""Wall types and collision transients. For each ether cut, the 7 K-suffixes
of the settled wall (a wall type, named by its sorted suffix set), the
suffixes seen only during A-glider arrivals, and the longest run of 1s and
of 0s seen within K cells of the wall over the whole run.
Usage: python3 wall2.py [L] [T] [K]
"""
import sys
def rule(a, b, c): return (110 >> (a * 4 + b * 2 + c)) & 1
def step(x):
    e = [0, 0] + x + [0, 0]
    return [rule(e[i - 1], e[i], e[i + 1]) for i in range(1, len(e) - 1)]
E0 = [int(c) for c in "00010011011111"]
L = int(sys.argv[1]) if len(sys.argv) > 1 else 280
T = int(sys.argv[2]) if len(sys.argv) > 2 else 2500
K = int(sys.argv[3]) if len(sys.argv) > 3 else 6
types = {}
for cut in range(14):
    x = [E0[(i + cut) % 14] for i in range(L)]
    while x[-1] == 0: x.pop()
    sufs = []
    for t in range(T):
        sufs.append(''.join(map(str, x[len(x) - K:]))); x = step(x)
        while x[-1] == 0: x.pop()
    settled = frozenset(sufs[200:300])
    allset = set(sufs[30:])
    trans = sorted(allset - settled)
    types.setdefault(settled, []).append(cut)
    r1 = max(len(s) - len(s.lstrip('1')) for s in sufs[30:] for s in [s[::-1]])
    print(f"cut {cut:2d}: settled {sorted(settled)}  transient-only {trans}")
print()
for s, cuts in types.items(): print('wall type', sorted(s), 'from cuts', cuts)
