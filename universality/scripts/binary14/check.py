#!/usr/bin/env python3
"""The (14, 2) machine of haskallcurry/UTMs against two reference systems.

Written from the transition table and the tape layout of section 1 and 2 of
their docs/Binary14.md, not from their proof or their tools.

  bit queue    commands A (append) and D (delete) in a cyclic string whose
               length is a power of two; A appends 1 if the first bit of the
               queue is 0 and 01 if it is 1; D removes the first bit, and on
               the empty queue halts.
  word queue   lean/Utmost/WordQueue.lean: a cyclic list of words; a step
               removes the first bit b and appends, at the site w, w with its
               ones doubled if b = 1 and two ones per letter if b = 0.

Run: python3 check.py [seed]
"""
import random
import sys

SPEC = ("0RB1RA_0RG1RA_---1LH_1RE1RD_0RC0LC_0RG1RF_1LD1RF_0LI1LH_1LN1LH_"
        "0RA1RK_0RJ1RL_0RD1RM_1RL0RJ_0RJ1RE")
START = 7  # state L of the source, the eighth row


def parse(spec):
    table = []
    for row in spec.split("_"):
        ent = []
        for i in range(0, len(row), 3):
            e = row[i:i + 3]
            ent.append(None if e == "---" else
                       (int(e[0]), 1 if e[1] == "R" else -1, ord(e[2]) - 65))
        table.append(ent)
    return table


TABLE = parse(SPEC)


class Machine:
    def __init__(self, cells, pos, state):
        self.tape = dict(enumerate(cells))
        self.pos, self.state, self.steps = pos, state, 0
        self.used = set()

    def step(self):
        """False when the entry read is the halt."""
        s = self.tape.get(self.pos, 0)
        self.used.add((self.state, s))
        e = TABLE[self.state][s]
        self.steps += 1
        if e is None:
            return False
        w, d, q = e
        self.tape[self.pos] = w
        self.pos += d
        self.state = q
        return True

    def right_of(self, p):
        hi = max([k for k, v in self.tape.items() if v] + [p])
        return [self.tape.get(k, 0) for k in range(p + 1, hi + 1)]


def enc(bits):
    """The register whose last cell under prefix XOR runs through `bits`."""
    if len(bits) == 1:
        return list(bits)
    h = len(bits) // 2
    u, v = bits[:h], bits[h:]
    return enc([a ^ b for a, b in zip(u, v)]) + enc(v)


def layout(cmds, queue):
    """Pairs 1b of the packed commands, delimiter, gap 11, marker, queue."""
    cells = []
    for b in enc(cmds):
        cells += [1, b]
    delim = len(cells)
    return cells + [0, 1, 1, 0] + list(queue), delim


def queue_of(m, delim):
    """The queue on the tape: what follows the gap of ones and the marker."""
    r = m.right_of(delim)
    g = 0
    while g < len(r) and r[g] == 1:
        g += 1
    return r[g + 1:], g


def run_to_rest(m, delim, limit):
    """Run to the next time the head is on the delimiter in state L."""
    for _ in range(limit):
        if not m.step():
            return "halt"
        if m.state == START and m.pos == delim:
            return "rest"
    return "limit"


def valid_queue(rng, n):
    q = []
    for _ in range(n):
        q += [1] if rng.random() < 0.5 else [0, 1]
    return q


def test_bit_queue(rng, trials):
    cmp_count = halts = 0
    used = set()
    for _ in range(trials):
        d = rng.randint(1, 5)
        n = 1 << d
        cmds = [1 if rng.random() < 0.45 else 0 for _ in range(n)]  # 1 = D
        if 1 not in cmds:
            cmds[rng.randrange(n)] = 1
        queue = valid_queue(rng, rng.randint(0, 5))
        cells, delim = layout(cmds, queue)
        m = Machine(cells, delim, START)
        ref, i, ok = list(queue), 0, True
        for _ in range(400):
            c = cmds[i % n]
            if c == 0 and not ref:
                break  # A on the empty queue: outside the model
            if c == 1 and not ref:
                assert run_to_rest(m, delim, 10 ** 6) == "halt", (cmds, queue)
                assert m.state == 2 and m.tape.get(m.pos, 0) == 0
                halts += 1
                ok = False
                break
            if c == 0:
                ref = ref + ([0, 1] if ref[0] else [1])
            else:
                ref = ref[1:]
            i += 1
            assert run_to_rest(m, delim, 10 ** 6) == "rest", (cmds, queue, i)
            got, _ = queue_of(m, delim)
            assert got == ref, (cmds, queue, i, got, ref)
            cmp_count += 1
            if len(ref) > 300:
                break
        used |= m.used
    return cmp_count, halts, used


def emit(b, w):
    out = []
    for x in w:
        out += [1, 1] if (not b or x) else [0]
    return out


def site(n, w):
    """The commands of one site: n pairs of runs, the last len(w) sampling."""
    cmds = [1, 1] * (n - len(w))
    for x in w:
        cmds += ([1] + [0] * (2 * n) + [1]) if x else ([0] * (2 * n) + [1, 1])
    return cmds


def block(n, b):
    return ([0, 1] if b else [1, 1]) * n


def programs(z, rng):
    """A random program of price 2^z."""
    left, p = 1 << z, []
    while left:
        k = rng.randint(0, left - 1)
        p.append([rng.randint(0, 1) for _ in range(k)])
        left -= k + 1
    rng.shuffle(p)
    return p


def test_word_queue(rng, trials, zs):
    cmp_count = halts = 0
    used = set()
    for _ in range(trials):
        z = rng.choice(zs)
        n = 1 << (z + 1)
        p = programs(z, rng)
        xs = [rng.randint(0, 1) for _ in range(rng.randint(0, 4))]
        cmds = [c for w in p for c in site(n, w)]
        assert len(cmds) == 1 << (2 * z + 2), (p, len(cmds))
        cells, delim = layout(cmds, [b for x in xs for b in block(n, x)])
        m = Machine(cells, delim, START)
        prog, data = [list(w) for w in p], list(xs)
        for _ in range(60):
            if not data:
                assert run_to_rest(m, delim, 10 ** 7) == "halt", (p, xs)
                assert m.state == 2 and m.tape.get(m.pos, 0) == 0
                halts += 1
                break
            w = prog[0]
            data = data[1:] + emit(data[0], w)
            prog = prog[1:] + [w]
            for _ in range(len(site(n, w))):
                assert run_to_rest(m, delim, 10 ** 7) == "rest", (p, xs)
            got, _ = queue_of(m, delim)
            want = [b for x in data for b in block(n, x)]
            assert got == want, (p, xs, got, want)
            cmp_count += 1
            if len(data) > 12:
                break
        used |= m.used
    return cmp_count, halts, used


def examples():
    out = []
    for word in ("1010111010101011011010", "111010110110011"):
        m = Machine([int(c) for c in word], 0, START)
        while m.step():
            pass
        out.append((word, m.steps, len(m.used)))
    return out


if __name__ == "__main__":
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 14
    rng = random.Random(seed)
    for word, steps, used in examples():
        print(f"example {word}: halts at step {steps}, {used} of 28 entries read")
    c, h, u = test_bit_queue(rng, 3000)
    print(f"bit queue: 3000 programs, {c} queue comparisons, {h} halts, "
          f"{len(u)} of 28 entries read")
    c, h, u2 = test_word_queue(rng, 300, [1, 2, 3])
    print(f"word queue: 300 programs, {c} data comparisons, {h} halts, "
          f"{len(u2)} of 28 entries read")
    print("entries never read:", sorted(
        (chr(65 + q) + str(s)) for q in range(14) for s in range(2)
        if (q, s) not in (u | u2)))
