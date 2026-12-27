#!/usr/bin/env python3
"""The (4, 5) machine of haskallcurry/UTMs against two reference systems.

Written from the transition table and the layout in their docs/FourFive.md,
not from their proof or their tools (their own test is tools/check_fourfive.py).

    0RC3LA4LA1LA2LA_2LA3RB4RB1RB2RC_---3RD4RD2RC1RB_1LA3RD4RD3RA3LA

Tape at rest, head on the blank at the left, state A:

    _  register (3 4)  gap (1 ...)  gate (3 closed, 4 open)  digits (1 2)

A digit 1 is the bit string `1`, a digit 2 is `0 1`, an open gate is one more
`1` in front. The register is ais523's, with everything up to its first 1
left out; the sweep starts with carry one.

  bit queue    the queue of ../../14x2.md section 7, in this table's order:
               D removes the first bit and the gate remembers it; A appends
               1 if that bit was 0 and 0 1 if it was 1. D on the empty queue
               halts. One more way to halt, which a program has to avoid:
               an A when the bit just removed was the 0 of the last digit.
  word queue   lean/Utmost/WordQueue.lean, on blocks of pairs as for the
               (14, 2), with the letters of a site first and its idle pairs
               last, and the string rotated so that it starts with the
               delete that ends it.

Run: python3 check45.py [seed]     (about a minute)
"""
import random
import sys

SPEC = "0RC3LA4LA1LA2LA_2LA3RB4RB1RB2RC_---3RD4RD2RC1RB_1LA3RD4RD3RA3LA"


def parse(spec):
    table = []
    for row in spec.split("_"):
        table.append([None if row[i:i + 3] == "---" else
                      (int(row[i]), 1 if row[i + 1] == "R" else -1, ord(row[i + 2]) - 65)
                      for i in range(0, len(row), 3)])
    return table


TABLE = parse(SPEC)


class Machine:
    """Cell 0 is the blank left of the word."""

    def __init__(self, word):
        self.tape = {i + 1: s for i, s in enumerate(word)}
        self.pos, self.state, self.steps, self.used = 0, 0, 0, set()

    def step(self):
        """False when the entry read is the halt."""
        s = self.tape.get(self.pos, 0)
        self.used.add((self.state, s))
        e = TABLE[self.state][s]
        self.steps += 1
        if e is None:
            return False
        self.tape[self.pos], self.pos, self.state = e[0], self.pos + e[1], e[2]
        return True

    def to_rest(self, limit=10 ** 7):
        """Run to the next time the head is on cell 0 in state A."""
        for _ in range(limit):
            if not self.step():
                return "halt"
            if self.state == 0 and self.pos == 0:
                return "rest"
        return "limit"

    def stream(self):
        """(gate open, bits) read off the tape at rest."""
        i = 1
        while self.tape.get(i, 0) >= 3:
            i += 1
        assert self.tape.get(i, 0) == 1, "no gap"
        while self.tape.get(i, 0) == 1:
            i += 1
        gate = self.tape.get(i, 0)
        assert gate in (3, 4), "no gate"
        bits = [1] if gate == 4 else []
        i += 1
        while self.tape.get(i, 0):
            assert self.tape[i] in (1, 2), "a high digit in the data"
            bits += [1] if self.tape[i] == 1 else [0, 1]
            i += 1
        return gate == 4, bits


def enc(bits):
    """The register whose last cell under prefix XOR runs through `bits`."""
    if len(bits) == 1:
        return list(bits)
    h = len(bits) // 2
    u, v = bits[:h], bits[h:]
    return enc([a ^ b for a, b in zip(u, v)]) + enc(v)


def digits(bits):
    out, i = [], 0
    while i < len(bits):
        if bits[i]:
            out.append(1)
            i += 1
        else:
            assert bits[i + 1] == 1
            out.append(2)
            i += 2
    return out


def word(cmds, bits, gap=1):
    """cmds in the order the machine runs them (1 = delete)."""
    reg = enc(cmds)
    reg = reg[reg.index(1) + 1:]
    return [3 + b for b in reg] + [1] * gap + [3] + digits(bits)


class BitQueue:
    def __init__(self, bits):
        self.q, self.last = list(bits), 1      # a closed gate is "the last bit was 1"

    def step(self, c):
        """None, or 'halt' (delete on the empty queue), or 'early'."""
        if c:
            if not self.q:
                return "halt"
            self.last = self.q.pop(0)
        elif self.last == 0 and self.q == [1]:
            return "early"
        else:
            self.q += [0, 1] if self.last else [1]
        return None


def test_bit_queue(rng, trials):
    cmp_count = halts = early = 0
    used = set()
    for _ in range(trials):
        n = 1 << rng.randint(0, 5)
        cmds = [1 if rng.random() < rng.choice((0.3, 0.5, 0.7)) else 0 for _ in range(n)]
        if 1 not in cmds:
            cmds[rng.randrange(n)] = 1
        bits = []
        for _ in range(rng.randint(0, 5)):
            bits += [1] if rng.random() < 0.5 else [0, 1]
        m, ref = Machine(word(cmds, bits, rng.randint(1, 3))), BitQueue(bits)
        for i in range(400):
            end = ref.step(cmds[i % n])
            got = m.to_rest()
            if end:
                assert got == "halt" and m.state == 2 and m.tape.get(m.pos, 0) == 0, (cmds, bits, i)
                halts += end == "halt"
                early += end == "early"
                break
            assert got == "rest", (cmds, bits, i, got)
            gate, s = m.stream()
            assert s == ref.q and gate == (ref.last == 0), (cmds, bits, i, s, ref.q)
            cmp_count += 1
            if len(ref.q) > 300:
                break
        used |= m.used
    return cmp_count, halts, early, used


def emit(b, w):
    out = []
    for x in w:
        out += [1, 1] if (not b or x) else [0]
    return out


def site(n, w, letters_first=True):
    """The runs of one site, each `A^k D`: n pairs of runs."""
    idle = [1, 1] * (n - len(w))
    letters = []
    for x in w:
        letters += ([1] + [0] * (2 * n) + [1]) if x else ([0] * (2 * n) + [1, 1])
    return letters + idle if letters_first else idle + letters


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


def test_word_queue(rng, trials, zs, letters_first=True):
    cmp_count = halts = early = 0
    used = set()
    for _ in range(trials):
        z = rng.choice(zs)
        n = 1 << (z + 1)
        p = programs(z, rng)
        xs = [rng.randint(0, 1) for _ in range(rng.randint(0, 4))]
        logical = [c for w in p for c in site(n, w, letters_first)]
        assert len(logical) == 1 << (2 * z + 2) and logical[-1] == 1
        m = Machine(word([1] + logical[:-1], [b for x in xs for b in block(n, x)]))
        prog, data = [list(w) for w in p], list(xs)
        for _ in range(60):
            if not data:
                assert m.to_rest() == "halt" and m.state == 2, (p, xs)
                halts += 1
                break
            w = prog[0]
            data = data[1:] + emit(data[0], w)
            prog = prog[1:] + [w]
            ok = True
            for _ in range(len(site(n, w))):
                if m.to_rest() != "rest":
                    ok = False
                    break
            if not ok:
                assert not letters_first, ("halt inside a site", p, xs)
                early += 1
                break
            _, got = m.stream()
            assert got == [b for x in data for b in block(n, x)], (p, xs)
            cmp_count += 1
            if len(data) > 12:
                break
        used |= m.used
    return cmp_count, halts, early, used


def example():
    m = Machine([int(c) for c in "434132222"])
    while m.step():
        pass
    cells = "".join(str(m.tape.get(i, 0)) for i in range(0, max(m.tape) + 1))
    return m.steps, len(m.used), cells, m.pos


if __name__ == "__main__":
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 45)
    steps, used, cells, pos = example()
    print(f"example 434132222: halts at step {steps} ({steps - 1} instructions and the halt), "
          f"{used} of 20 entries read; tape {cells}, head on cell {pos}")
    c, h, e, u = test_bit_queue(rng, 3000)
    print(f"bit queue: 3000 strings, {c} queue comparisons, {h} halts on the empty queue, "
          f"{e} halts at an append with nothing behind an open gate, {len(u)} of 20 entries read")
    c, h, e, u2 = test_word_queue(rng, 300, [1, 2, 3])
    print(f"word queue, letters first: 300 programs, {c} data comparisons, {h} halts on empty data, "
          f"{e} early halts, {len(u2)} of 20 entries read")
    c, h, e, _ = test_word_queue(rng, 300, [1, 2, 3], letters_first=False)
    print(f"word queue, idle pairs first (the (14, 2) order): 300 programs, {c} comparisons, "
          f"{h} halts on empty data, {e} early halts")
    print("entries never read:", sorted(
        "ABCD"[q] + str(s) for q in range(4) for s in range(5) if (q, s) not in (u | u2)))
