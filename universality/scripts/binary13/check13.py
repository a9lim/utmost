#!/usr/bin/env python3
"""The (13, 2) machine of haskallcurry/UTMs against a reference parity queue.

Written from the transition table and the tape layout of their
docs/Binary13.md, not from their proof or their tools.

  parity queue   commands D (pop) and A (push) in a cyclic string whose
                 length is a power of two, every push after a pop. D removes
                 the first bit, and halts on the empty queue. A appends 101
                 if the queue holds an even number of zeros and 0101 if it
                 holds an odd number.

Checks: the two runs of the guide (68 and 1,168 moves), then random command
strings on random queues of the words 1 and 01, comparing the queue after
every command and the command at which the machine halts.

Run: python3 check13.py [seed]
"""
import random
import sys

SPEC = ("0RB1RA_0RI1RB_1RJ1RD_0RU0LD_1RM1RA_0RP0LL_0LM1LL_1LF1LL_---1LL_"
        "0RA1RV_0RU1RW_0RD1RX_1RW0RU")
NAMES = "ABDFIJLMPUVWX"   # the source's names, in row order
START = NAMES.index("L")


def parse(spec):
    table = []
    for row in spec.split("_"):
        ent = []
        for i in range(0, len(row), 3):
            e = row[i:i + 3]
            ent.append(None if e == "---" else
                       (int(e[0]), 1 if e[1] == "R" else -1, NAMES.index(e[2])))
        table.append(ent)
    return table


TABLE = parse(SPEC)


class Machine:
    def __init__(self, cells, pos, state=START):
        self.tape = dict(enumerate(cells))
        self.pos, self.state, self.steps = pos, state, 0
        self.used = set()
        self.left = min(k for k, v in self.tape.items() if v)

    def step(self):
        """False when the entry read is the halt."""
        s = self.tape.get(self.pos, 0)
        self.used.add((self.state, s))
        e = TABLE[self.state][s]
        if e is None:
            return False
        self.steps += 1
        w, d, q = e
        self.tape[self.pos] = w
        if w and self.pos < self.left:
            self.left = self.pos
        self.pos += d
        self.state = q
        return True

    def cells(self):
        on = [k for k, v in self.tape.items() if v]
        return [self.tape.get(k, 0) for k in range(min(on), max(on) + 1)], min(on)


def enc(bits):
    """The register whose last cell under prefix XOR runs through `bits`."""
    if len(bits) == 1:
        return list(bits)
    h = len(bits) // 2
    u, v = bits[:h], bits[h:]
    return enc([a ^ b for a, b in zip(u, v)]) + enc(v)


def layout(cmds, gap, queue):
    """Pairs 1b of the packed commands, delimiter, gap of ones, marker, queue."""
    cells = []
    for b in enc(cmds):
        cells += [1, b]
    return cells + [0] + [1] * gap + [0] + list(queue)


def queue_of(m):
    """The queue on the tape at a turn: what follows the marker."""
    cells, lo = m.cells()
    cells = cells + [0, 0]      # an empty queue leaves the marker blank
    i = 0
    while cells[i] == 1:        # pairs 1b up to the delimiter
        i += 2
    i += 1
    while cells[i] == 1:        # the gap
        i += 1
    return cells[i + 1:-2]


def at_turn(m):
    """State L on the blank cell left of everything written."""
    return (m.state == START and m.pos < m.left
            and m.tape.get(m.pos, 0) == 0)


def reference(cmd, q):
    """One command; None for the halt. D is 1 and A is 0."""
    if cmd:
        return None if not q else q[1:]
    return q + ([1, 0, 1] if q.count(0) % 2 == 0 else [0, 1, 0, 1])


def published():
    for word, moves in (("1000011110001", 68),
                        ("111110101010101101101101", 1168)):
        m = Machine([int(c) for c in word], 0)
        while m.step():
            pass
        assert m.steps == moves and len(m.used) == 26, (word, m.steps)
        print(f"  {word}: {m.steps} moves, {len(m.used)} of 26 entries read")


def random_cmds(rng, d):
    """A cyclic string of 2^d commands, groups of pops and one push."""
    n = 1 << d
    while True:
        cmds = []
        while len(cmds) < n:
            k = rng.randint(1, 5)
            cmds += [1] * k + [0]
        if len(cmds) == n:
            return cmds


def random_queue(rng, words):
    q = []
    for _ in range(words):
        q += [1] if rng.random() < 0.5 else [0, 1]
    return q


def trial(rng, limit):
    cmds = random_cmds(rng, rng.randint(1, 5))
    q = random_queue(rng, rng.randint(0, 12))
    m = Machine([0] + layout(cmds, rng.randint(2, 4), q), 0)
    done = 0
    while done < limit:
        want = reference(cmds[done % len(cmds)], q)
        halted = False
        while True:
            if not m.step():
                halted = True
                break
            if at_turn(m):
                break
            assert m.steps < 10 ** 7
        if want is None:
            assert halted, ("no halt", cmds, done)
            return "halt", m.used
        assert not halted, ("early halt", cmds, done)
        got = queue_of(m)
        assert got == want, (cmds, done, got, want)
        q = want
        done += 1
    return "running", m.used


def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 13
    rng = random.Random(seed)
    print("the guide's two runs")
    published()
    tally, used = {}, set()
    for _ in range(3000):
        out, u = trial(rng, 200)
        tally[out] = tally.get(out, 0) + 1
        used |= u
    print(f"parity queue, seed {seed}: {tally}, "
          f"{len(used)} of 26 entries read, 0 failures")


if __name__ == "__main__":
    main()
