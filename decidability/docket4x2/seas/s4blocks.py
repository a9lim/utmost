#!/usr/bin/env python3
"""Test S4's block hypothesis: r = blocks + terminal + s, blocks B_a = 1^a 0 1 0 -> 1 0^(a+2), Z = 000 -> 000,
terminal 1^b 0 0 -> 1 0^(b-1) 1; s untouched (absolutely: r' cell i aligned with r cell i+1)."""
import sys, itertools, random
from s4loc import nextB
def T(r, a=4):
    w = [1] + [0] * a + r
    res = nextB(w)
    if res[0] != 'ok': return res[0]
    tape, pos = res[1], res[2]
    nz = [k for k, v in tape.items() if v]
    lo = min(nz + [-len(w)])
    new = [tape.get(pos - 1 - i, 0) for i in range(pos - lo)]
    assert new[:a + 4] == [1] + [0] * (a + 3)
    return new[a + 4:]
def trim(w):
    w = list(w)
    while w and w[-1] == 0: w.pop()
    return w
if __name__ == '__main__':
    random.seed(1)
    bad = 0; tot = 0
    for it in range(int(sys.argv[1])):
        blocks = []; out = []
        for _ in range(random.randint(0, 4)):
            if random.random() < 0.25:
                blocks += [0, 0, 0]; out += [0, 0, 0]
            else:
                a = random.randint(0, 4); blocks += [1] * a + [0, 1, 0]; out += [1] + [0] * (a + 2)
        b = random.randint(1, 4)
        blocks += [1] * b + [0, 0]; out += [1] + [0] * (b - 1) + [1]
        s = [random.randint(0, 1) for _ in range(random.randint(0, 6))]
        r = blocks + s
        got = T(r)
        want = out + s
        tot += 1
        if isinstance(got, str) or trim(got) != trim(want):
            bad += 1
            if bad < 15: print('r=%s got=%s want=%s' % (''.join(map(str, r)), got if isinstance(got, str) else ''.join(map(str, got)), ''.join(map(str, want))))
    print('bad', bad, 'of', tot)
