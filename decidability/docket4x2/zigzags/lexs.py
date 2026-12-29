import sys, random
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from cyc import cycle23
from gaps import gaps
from test_pot import transitions
from collections import Counter
def S(L, R):
    gl = gaps(L)
    b = None
    for i in range(1, len(gl)):
        if gl[i] == 0: b = i; break
    G = gl[:b]
    return list(reversed(G)) + ['|'] + gaps(R)
def firstdiff(a, b):
    for i, (x, y) in enumerate(zip(a, b)):
        if x != y: return i, x, y
    return None
cnt = Counter(); worst = 0
for L, R, m in transitions(20000, 14):
    a = S(L, R); b = S(m[1], m[2])
    fd = firstdiff(a, b)
    if fd is None: cnt['prefix'] += 1; continue
    i, x, y = fd
    if x == '|' or y == '|': cnt['bar'] += 1; continue
    if y < x: cnt['dec'] += 1
    else:
        cnt['inc'] += 1
        if cnt['inc'] < 5: print(a, '->', b, ' '.join(m[-1]))
print(cnt)
