"""Core for the (2, 12) parity-queue lane (notes: ../../2x12-parity.md).

A two-state machine from readable rules, the prefix-XOR register of
ais523's (2, 14) as the (2, 13) uses it (blank = register's q, left end
creeps), and the parity queue of haskallcurry's (13, 2) as a reference.

States are '0' and '1' (A and B in the repository's format).
"""
import random

DIGITS = '0123456789abcdefghij'

REG = """
0 P -> p L 0
1 P -> p R 1
0 p -> P L 0
1 p -> q R 0
0 q -> P R 1
"""


class Machine:
    def __init__(self, symbols, rules, start='1'):
        self.symbols, self.start = list(symbols), start
        self.blank = symbols[0]
        self.delta = {}
        for line in rules.split('\n'):
            line = line.split('#')[0].strip()
            if not line:
                continue
            lhs, rhs = line.split('->')
            q, s = lhs.split()
            assert q in '01' and s in self.symbols, line
            assert (q, s) not in self.delta, 'duplicate ' + line
            f = rhs.split()
            if f == ['halt']:
                self.delta[(q, s)] = None
            else:
                w, d, nq = f
                assert w in self.symbols and d in 'LR' and nq in '01', line
                self.delta[(q, s)] = (w, -1 if d == 'L' else 1, nq)

    def spec(self):
        rows = []
        for q in '01':
            row = ''
            for s in self.symbols:
                if (q, s) not in self.delta:
                    row += '???'
                    continue
                d = self.delta[(q, s)]
                row += '---' if d is None else (
                    DIGITS[self.symbols.index(d[0])] + ('L' if d[1] < 0 else 'R')
                    + 'AB'[int(d[2])])
            rows.append(row)
        return '_'.join(rows)

    def entries(self):
        return len(self.delta)


class Run:
    """A tape that grows on both sides; `pos` is an absolute index."""

    def __init__(self, m, cells, pos, state=None):
        self.m = m
        self.off = 0
        self.t = list(cells)
        self.pos = pos
        self.state = state or m.start
        self.steps = 0
        self.used = set()
        self.halted = False
        self.undef = None

    def read(self, i):
        j = i + self.off
        if 0 <= j < len(self.t):
            return self.t[j]
        return self.m.blank

    def write(self, i, c):
        j = i + self.off
        while j < 0:
            self.t[0:0] = [self.m.blank] * 256
            self.off += 256
            j += 256
        while j >= len(self.t):
            self.t.extend([self.m.blank] * 256)
        self.t[j] = c

    def step(self):
        s = self.read(self.pos)
        key = (self.state, s)
        self.used.add(key)
        if key not in self.m.delta:
            self.undef = key
            return False
        d = self.m.delta[key]
        if d is None:
            self.halted = True
            return False
        self.write(self.pos, d[0])
        self.pos += d[1]
        self.state = d[2]
        self.steps += 1
        return True

    def show(self, lo=None, hi=None):
        cells = [(i - self.off, c) for i, c in enumerate(self.t) if c != self.m.blank]
        if lo is None:
            lo = min([i for i, _ in cells] + [self.pos])
        if hi is None:
            hi = max([i for i, _ in cells] + [self.pos])
        out = ''
        for i in range(lo, hi + 1):
            c = self.read(i)
            out += f'[{c}]' if i == self.pos else c
        return f'{self.state} {out}'


# ---- the register ----------------------------------------------------------
def xor_encode(seq):
    if len(seq) == 1:
        return list(seq)
    h = len(seq) // 2
    a, b = seq[:h], seq[h:]
    return xor_encode([x ^ y for x, y in zip(a, b)]) + xor_encode(b)


def reg_cells(cmds):
    """Register that leaves in state c for each c of `cmds` in turn, for
    ever; len(cmds) a power of two. A state-0 exit is followed by a spurious
    state-1 exit, which is not in `cmds`. Left end `P P`."""
    n = len(cmds)
    assert n & (n - 1) == 0, 'command string must have length 2^m'
    inv = [1 - c for c in cmds]
    reg = xor_encode(inv)
    return ['P', 'P'] + ['P' if c else 'p' for c in reg]


# ---- the parity queue (upstream UTMs/Binary13) ------------------------------
def token(even):
    """Upstream `token`: on a queue with an even number of zeros 1 0 1 (S),
    on an odd one 0 1 0 1 (T)."""
    return [1, 0, 1] if even else [0, 1, 0, 1]


def pq_step(cmd, q):
    """cmd 'D' (pop) or 'A' (push). Returns the new queue, None on halt."""
    if cmd == 'D':
        return None if not q else q[1:]
    return q + token(q.count(0) % 2 == 0)


def random_groups(rng, d, kmax=5):
    """Cyclic program of 2^d commands: groups D^k A, k >= 1."""
    n = 1 << d
    while True:
        cmds = []
        while len(cmds) < n:
            k = rng.randint(1, kmax)
            cmds += ['D'] * k + ['A']
        if len(cmds) == n:
            return cmds


def random_good_queue(rng, words):
    """A queue of the words 1 and 0 1 with an odd number of zeros (Good)."""
    while True:
        q = []
        for _ in range(words):
            q += [1] if rng.random() < 0.5 else [0, 1]
        if q.count(0) % 2 == 1:
            return q
