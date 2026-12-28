"""Strict Grill Tag in number form, checked against the bit form.

Notes: ../../strict-device.md, section 1. The bit form is `Strict` of
../after-14x2/strict.py, which agrees with the tables SF and SG37 there.

Number form. A program is a cyclic list of runs k (the count of command-0
before each command-1). The queue is a list of numbers; the number a is the
bits (1 0)^a 0. Reading a at run p needs k = 0 at p+1, p+3, ..., p+2a-1 and
at p+2a, appends k[p], k[p+2], ..., k[p+2a-2], and moves p on by 2a+1.

    python3 numform.py          # a few seconds
"""
import random
import sys
import os

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'after-14x2'))
from strict import Strict  # noqa: E402


def bits_of(nums):
    out = []
    for a in nums:
        out += [1, 0] * a + [0]
    return out


def nums_of(bits):
    out, a, i = [], 0, 0
    while i < len(bits):
        if bits[i] == 1:
            assert bits[i + 1] == 0
            a, i = a + 1, i + 2
        else:
            out.append(a)
            a, i = 0, i + 1
    assert a == 0, 'ends inside a number'
    return out


def commands(ks):
    c = []
    for k in ks:
        c += [0] * k + [1]
    return c


class Num:
    def __init__(self, ks, nums, p=0):
        self.k, self.q, self.p = list(ks), list(nums), p

    def kk(self, i):
        return self.k[i % len(self.k)]

    def read(self):
        """Read one number. Returns None, 'halt' or 'empty'."""
        if not self.q:
            return 'empty'
        a, p = self.q[0], self.p
        if any(self.kk(p + j) for j in range(1, 2 * a + 1, 2)) or self.kk(p + 2 * a):
            return 'halt'
        self.q = self.q[1:] + [self.kk(p + 2 * j) for j in range(a)]
        self.p = p + 2 * a + 1
        return None


def cross_check(rng, trials=3000):
    """The two forms number by number, from the same program and queue."""
    agree = halts = 0
    for _ in range(trials):
        n = rng.randint(4, 24)
        ks = [rng.choice([0, 0, 0, 0, 1, 2, 3]) for _ in range(n)]
        nums = [rng.choice([0, 0, 1, 1, 2, 3]) for _ in range(rng.randint(1, 8))]
        N = Num(ks, nums)
        c = commands(ks)
        S = Strict(bits_of(nums))
        ci = 0
        for _ in range(60):
            # the bit form takes one number's worth of runs: 2a+1 runs
            a = N.q[0] if N.q else 0
            r = N.read()
            want = None
            for _run in range(2 * a + 1 if r != 'empty' else 1):
                while True:
                    cmd = c[ci % len(c)]
                    ci += 1
                    e = S.step(cmd)
                    if e:
                        want = e
                        break
                    if cmd == 1:
                        break
                if want:
                    break
            if r or want:
                assert r == want, (ks, nums, r, want)
                halts += r == 'halt'
                break
            assert tuple(bits_of(N.q)) == S.view(), (ks, nums)
        agree += 1
    return agree, halts


if __name__ == '__main__':
    rng = random.Random(7)
    a, h = cross_check(rng)
    print(f'number form = bit form on {a} random programs ({h} ended in the halt)')


def trace(ks, nums, p=0, limit=10 ** 5):
    """Read every number of `nums` once. Returns the emitted list of
    (value, program position, index of the window that emitted it), or
    'halt'."""
    out, k = [], len(ks)
    for w, a in enumerate(nums):
        if any(ks[(p + j) % k] for j in range(1, 2 * a + 1, 2)) or ks[(p + 2 * a) % k]:
            return 'halt'
        out += [(ks[(p + 2 * j) % k], p + 2 * j, w) for j in range(a)]
        p += 2 * a + 1
    return out


def gap_law(rng, trials=4000):
    """Between two consecutive live emissions (at x < y, windows u <= v) the
    count of zeros emitted is (y - x - 2)/2 if u == v and
    (y - x - 3 - (v - u - 1))/2 otherwise."""
    checked = 0
    for _ in range(trials):
        n = rng.randint(30, 80)
        ks = [0] * n
        for i in rng.sample(range(n), rng.randint(2, 6)):
            ks[i] = rng.randint(1, 4)
        nums = [rng.choice([0, 0, 0, 1, 2, 3, 5]) for _ in range(rng.randint(3, 20))]
        t = trace(ks, nums)
        if t == 'halt':
            continue
        live = [i for i, e in enumerate(t) if e[0]]
        for i, j in zip(live, live[1:]):
            (_, x, u), (_, y, v) = t[i], t[j]
            zeros = j - i - 1
            want = (y - x - 2) // 2 if u == v else (y - x - 3 - (v - u - 1)) // 2
            par = (y - x) % 2 == 0 if u == v else (y - x - 3 - (v - u - 1)) % 2 == 0
            assert par and zeros == want, (ks, nums, x, y, u, v, zeros)
            checked += 1
    return checked


if __name__ == '__main__':
    print(f'gap law holds on {gap_law(random.Random(8))} consecutive live pairs')


def index_law(rng, trials=4000):
    """Closed form of the gap law: the j-th live number written in a pass
    lands at output index (x_j - sigma_j)/2 + C, with x_j its program
    position, sigma_j the index of the window that wrote it, C one constant
    for the pass."""
    checked = 0
    for _ in range(trials):
        n = rng.randint(30, 80)
        ks = [0] * n
        for i in rng.sample(range(n), rng.randint(2, 6)):
            ks[i] = rng.randint(1, 4)
        nums = [rng.choice([0, 0, 0, 1, 2, 3, 5]) for _ in range(rng.randint(3, 20))]
        t = trace(ks, nums)
        if t == 'halt':
            continue
        cs = {2 * i - (x - w) for i, (v, x, w) in enumerate(t) if v}
        assert len(cs) <= 1, (ks, nums)
        checked += len(cs)
    return checked


if __name__ == '__main__':
    print(f'index law holds on {index_law(random.Random(9))} passes')
