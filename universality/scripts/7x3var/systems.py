"""Run-level simulators of the systems that the 20 + halt tables at (7, 3)
and (3, 7) run, for probes.  Notes: ../../7x3-variants.md.

A program is a cyclic list of runs k (k appends, then one delete).  The
queue is a list of bits.  `run_pass` reads one bit per run.

The four normalizing tables of after-14x2.md 3.2, in the form of
7x3-variants.md section 1: every bit read at a run k emits a base word, and
the marker bit emits one 0 more in front of it.

    table  base          marker  halts on
    N0     1^k           1       marker at k = 0
    M1     1^k           0       marker at k = 0
    N1     1 (0 1)^(k-1) 1       non-marker at k = 0
    M0     1 (0 1)^(k-1) 0       non-marker at k = 0

`check_against_strict` checks this against strict.py's Norm class, which is
the reference the tables were run against.
"""
import os
import random
import sys

HALT = 'halt'


def emit(name, b, k):
    """What bit b read at run k appends, or HALT."""
    if name in ('N0', 'M1'):
        marker = 1 if name == 'N0' else 0
        if b == marker:
            return HALT if k == 0 else [0] + [1] * k
        return [1] * k
    if name in ('N1', 'M0'):
        marker = 1 if name == 'N1' else 0
        if b == marker:
            return [0, 1] * k
        return HALT if k == 0 else [1] + [0, 1] * (k - 1)
    raise ValueError(name)


class Queue:
    """A queue with a pointer into a cyclic program of runs."""

    def __init__(self, name, runs, bits, ptr=0):
        self.name, self.runs = name, list(runs)
        self.q, self.h, self.ptr = list(bits), 0, ptr

    def __len__(self):
        return len(self.q) - self.h

    def step(self):
        """Read one bit. Returns None, 'empty' or HALT."""
        if self.h >= len(self.q):
            return 'empty'
        b = self.q[self.h]
        k = self.runs[self.ptr % len(self.runs)]
        e = emit(self.name, b, k)
        if e == HALT:
            return HALT
        self.h += 1
        self.ptr += 1
        self.q.extend(e)
        if self.h > 4096 and self.h > len(self.q) // 2:
            self.q, self.h = self.q[self.h:], 0
        return None

    def bits(self):
        return self.q[self.h:]

    def run_pass(self, cap=10 ** 6):
        """Read the bits that are in the queue now (one generation)."""
        n = len(self)
        for _ in range(n):
            r = self.step()
            if r:
                return r
        return None


def tokens(bits):
    """N1 and M0 queues as words over S = 1 and T = 0 1 (None if not)."""
    out, i = [], 0
    while i < len(bits):
        if bits[i] == 1:
            out.append('S')
            i += 1
        elif i + 1 < len(bits) and bits[i + 1] == 1:
            out.append('T')
            i += 2
        else:
            return None
    return ''.join(out)


def check_against_strict(trials=3000, seed=7):
    """Our emit() agrees with strict.py's Norm, command by command."""
    here = os.path.dirname(os.path.abspath(__file__))
    sys.path.insert(0, os.path.join(here, '..', 'after-14x2'))
    import strict
    rng = random.Random(seed)
    sysdef = {'N1': (1, 0), 'M1': (1, 1), 'N0': (0, 0), 'M0': (0, 1)}
    n_ok = 0
    for name, (n, single) in sysdef.items():
        for _ in range(trials):
            runs = [rng.choice((0, 0, 1, 1, 2, 3)) for _ in range(rng.randint(1, 7))]
            word = [rng.randint(0, 1) for _ in range(rng.randint(1, 8))]
            ref = strict.Norm(n, single, word)
            mine = Queue(name, runs, word)
            for r in range(40):
                k = runs[r % len(runs)]
                end = None
                for cmd in [0] * k + [1]:
                    end = end or ref.step(cmd)
                got = mine.step()
                if end == 'empty' or got == 'empty':
                    break
                assert (end == 'halt') == (got == HALT), (name, runs, word, r)
                if got == HALT:
                    break
                assert list(ref.view()) == mine.bits(), (name, runs, word, r)
                n_ok += 1
    return n_ok


def dual_rail_check(kmax=7):
    """Section 8 of 7x3-variants.md: in N1 the pair x, 1-x at runs k1, k2 >= 1
    writes (1-x, x)^k1 then 1 (01)^(k2-1); at k1 = 0 it asserts x = 1, at
    k2 = 0 it asserts x = 0.  M0 is N1 on the complemented input, so there
    the copies are (x, 1-x), not negated, and the assertions swap."""
    n = 0
    for name, flip in (('N1', 0), ('M0', 1)):
        for k1 in range(kmax + 1):
            for k2 in range(kmax + 1):
                for x in (0, 1):
                    a, b = emit(name, x, k1), emit(name, 1 - x, k2)
                    got = HALT if HALT in (a, b) else a + b
                    y = x ^ flip
                    halts = (k1 == 0 and y == 0) or (k2 == 0 and y == 1)
                    assert (got == HALT) == halts, (name, k1, k2, x, got)
                    if k1 and k2:
                        want = [1 - y, y] * k1 + [1] + [0, 1] * (k2 - 1)
                        assert got == want, (name, k1, k2, x, got, want)
                    n += 1
    # section 8, nesting: (u, 1-u) at runs 1, 2 (shift 0) and 2, 1 (shift 1)
    # writes cells 3, 4 = 1 0 and 1-u, u: a pair holding u AND shift
    for u in (0, 1):
        s0 = emit('N1', u, 1) + emit('N1', 1 - u, 2)
        s1 = emit('N1', u, 2) + emit('N1', 1 - u, 1)
        assert s0[:2] == s1[:2] == [1 - u, u] and s0[4:] == s1[4:] == [1]
        assert s0[2:4] == [1, 0] and s1[2:4] == [1 - u, u]
    return n


if __name__ == '__main__':
    print('runs compared with strict.Norm:', check_against_strict())
    print('dual-rail cases checked:', dual_rail_check())
