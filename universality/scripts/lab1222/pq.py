"""Bench for 2-symbol parity-queue tables on the layout of the (13, 2).

Layout (as in ../binary13/check13.py and ../lab122/cyclesearch.c):
    blank, pairs 1b (register), 0 (delimiter), 1^g (gap), 0 (marker), queue
The return state L stands on the blank left of everything written at a turn.
Tables are standard strings with a names string (one letter per row).
"""
import random

def parse(spec, names):
    tab = {}
    for r, row in enumerate(spec.split('_')):
        for s in (0, 1):
            e = row[3 * s:3 * s + 3]
            if e == '---':
                tab[(names[r], s)] = None
            elif e != '???':
                tab[(names[r], s)] = (int(e[0]), 1 if e[1] == 'R' else -1, e[2])
    return tab

def enc(bits):
    if len(bits) == 1:
        return list(bits)
    h = len(bits) // 2
    u, v = bits[:h], bits[h:]
    return enc([a ^ b for a, b in zip(u, v)]) + enc(v)

def layout(cmds, gap, queue):
    cells = []
    for b in enc(cmds):
        cells += [1, b]
    return cells + [0] + [1] * gap + [0] + list(queue)

def reference(cmd, q):
    """cmd 1 = pop (None = halt), 0 = push."""
    if cmd:
        return None if not q else q[1:]
    return q + ([1, 0, 1] if q.count(0) % 2 == 0 else [0, 1, 0, 1])

class TM:
    def __init__(self, tab, cells, start='L'):
        self.tab = tab
        self.t = dict(enumerate([0] + cells))
        self.pos, self.st, self.steps = 0, start, 0
        self.left = 1
    def step(self):
        s = self.t.get(self.pos, 0)
        key = (self.st, s)
        if key not in self.tab:
            return 'undef', key
        e = self.tab[key]
        if e is None:
            return 'halt', key
        w, d, q = e
        self.t[self.pos] = w
        if w and self.pos < self.left:
            self.left = self.pos
        self.pos += d
        self.st = q
        self.steps += 1
        return 'ok', key
    def at_turn(self, start='L'):
        return self.st == start and self.pos < self.left and self.t.get(self.pos, 0) == 0
    def cells(self):
        on = [k for k, v in self.t.items() if v]
        lo, hi = min(on), max(on)
        return [self.t.get(k, 0) for k in range(lo, hi + 1)]

def queue_of(m):
    c = m.cells() + [0, 0]
    i = 0
    while c[i] == 1:
        i += 2
    i += 1
    while c[i] == 1:
        i += 1
    return c[i + 1:-2]

def random_cmds(rng, d, kmax=5):
    n = 1 << d
    while True:
        cmds = []
        while len(cmds) < n:
            cmds += [1] * rng.randint(1, kmax) + [0]
        if len(cmds) == n:
            return cmds

def random_queue(rng, words):
    q = []
    for _ in range(words):
        q += [1] if rng.random() < 0.5 else [0, 1]
    return q

def run(tab, cmds, gap, q, limit, on_entry=None, maxsteps=10 ** 6):
    """Run `limit` commands against the reference; returns (outcome, info)."""
    m = TM(tab, layout(cmds, gap, q))
    done = 0
    while done < limit:
        cmd = cmds[done % len(cmds)]
        want = reference(cmd, q)
        while True:
            r, key = m.step()
            if on_entry:
                on_entry(key, cmd, q)
            if r != 'ok':
                return (r, done, key, want is None)
            if m.at_turn():
                break
            if m.steps > maxsteps:
                return ('steps', done, None, None)
        if want is None:
            return ('nohalt', done, None, None)
        got = queue_of(m)
        if got != want:
            return ('wrong', done, (got, want), None)
        q = want
        done += 1
    return ('running', done, None, None)
