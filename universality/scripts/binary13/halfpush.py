#!/usr/bin/env python3
"""The parity queue of the (13, 2) on the layouts of (3, 7) and (7, 3).

Notes: ../../13x2.md section 6. Uses the bench of ../after-14x2/strict.py.

The push of the parity queue is two half pushes. A half push H appends 1 if
the queue holds an even number of zeros and 0 1 if it holds an odd number,
and changes the first cell; two in a row append 1 0 1 or 0 1 0 1 and put the
first cell back.

  T37PQ   (3, 7), the toggle layout of X37; the first cell of the queue is
          the upper-case one. 21 instructions, no halt.
  FH73    (7, 3), the layout of FOLD; the carriers C and D count zeros.
          21 instructions, no halt.
  SEP74   (7, 4), FOLD with a separator symbol #. The carriers' count of
          zeros in the register gives the second half push the opposite
          start, so nothing changes the first cell. 22 instructions and a
          halt; not a frontier cell.

    python3 halfpush.py         # about 1 minute
"""
import itertools
import os
import random
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'after-14x2'))
import strict as S  # noqa: E402

T37PQ = '0RB1LA2LA5LA6LA3LA4LA_3LA1RB2RC5RB6RC4RB3RC_4LA2RC1RB5RC6RB5RA5LA'
FH73 = '0RC1LA2LB_0RD2LB1LA_0RE1RD2RC_1RF1RC2RD_0LF2RD1RC_2LG0LA0LA_0LA1LG2LG'
# columns _ 0 1 #
SEP74 = ('0RC1LA2LB---_0RD2LB1LA---_2LG1RE2RC3RC_---1RD2RD1RF_'
         '1RC1RC2RE3RE_---3LA3LA---_---1LG2LG3LA')


def parse4(spec):
    tab = {}
    for q, row in enumerate(spec.split('_')):
        for a in range(len(row) // 3):
            e = row[3 * a: 3 * a + 3]
            tab[(q, a)] = None if e == '---' else (int(e[0]), 1 if e[1] == 'R' else -1, ord(e[2]) - 65)
    return tab


# ---- the systems ---------------------------------------------------------------
def push(q, cmd):
    """The parity queue on bits: 1 pops, 0 pushes."""
    if cmd:
        return q[1:]
    return q + ([1, 0, 1] if q.count(0) % 2 == 0 else [0, 1, 0, 1])


def half(q, cmd):
    """On bits: 1 pops, 0 is the half push."""
    if cmd:
        return q[1:]
    return [q[0] ^ 1] + q[1:] + ([1] if q.count(0) % 2 == 0 else [0, 1])


class Cells:
    """The same on cells, 0 for the bit 1 and 1 for the bits 0 1; the half
    push changes the letter of the first cell."""

    def __init__(self, cells):
        self.q = list(cells)

    def step(self, cmd):
        if cmd:
            if self.q[0]:
                self.q[0] = 0
            else:
                self.q.pop(0)
                if not self.q:
                    return 'empty'
        else:
            self.q.append(sum(self.q) % 2)
            self.q[0] ^= 1
        return None

    def view(self):
        return tuple(self.q)


def bits(cells):
    return [b for c in cells for b in ([0, 1] if c else [1])]


# ---- two half pushes are a push ---------------------------------------------------
def identity(rng, trials=20000):
    n = 0
    for _ in range(trials):
        cells = [rng.randint(0, 1) for _ in range(rng.randint(1, 10))]
        ref, onbits, oncells = bits(cells), bits(cells), Cells(cells)
        for _ in range(rng.randint(1, 12)):
            k = rng.randint(1, 4)
            if len(ref) <= k:
                break
            for _ in range(k):
                ref, onbits = push(ref, 1), half(onbits, 1)
                assert oncells.step(1) is None
            ref = push(ref, 0)
            onbits = half(half(onbits, 0), 0)
            oncells.step(0)
            oncells.step(0)
            assert onbits == ref and bits(oncells.view()) == ref, cells
            n += 1
    return n


# ---- (3, 7) ----------------------------------------------------------------------
def view37(tape, left):
    i = left + 1
    while tape[i] not in (5, 6):
        i += 1
    q, j = [tape[i] - 5], i + 1
    while j < len(tape) and tape[j] != 0:
        assert tape[j] in (3, 4), 'upper case right of the first cell at a turn'
        q.append(tape[j] - 3)
        j += 1
    return tuple(q)


def check37(rng, trials=3000):
    tally, used = {}, set()
    for _ in range(trials):
        e = rng.randint(1, 5)
        c = [int(rng.random() < rng.choice((0.3, 0.5, 0.7))) for _ in range(2 ** e)]
        cells = [rng.randint(0, 1) for _ in range(rng.randint(1, 8))]
        left = 4
        tape = ([0] * (left + 1) + [1 + b for b in S.register(c)]
                + [5 + cells[0]] + [3 + d for d in cells[1:]])
        verdict, u = S.run(T37PQ, tape, left, (0,), left, view37, Cells(cells), c, 150)
        assert verdict.startswith('agree'), (c, cells, verdict)
        tally[verdict] = tally.get(verdict, 0) + 1
        used |= u
    return tally, len(used)


# ---- (7, 3) and (7, 4): a whole machine, commands read as they reach the separator -----
def sweeps(tab, sep_symbol, reg, garbage, queue, count):
    """[(state at the separator, queue then)], and how the run ended."""
    left = 6
    tape = ([0] * left + [1 + b for b in reg] + [1] * garbage + [sep_symbol]
            + [1 + b for b in queue] + [0] * (4 * count + 8))
    sep = left + len(reg) + garbage
    head, state, log = sep - 1, 0, []
    for _ in range(10 ** 7):
        s = tape[head]
        if head == sep and state in (2, 3, 4) and s == sep_symbol:
            q, j = [], head + 1
            while tape[j] != 0:
                q.append(tape[j] - 1)
                j += 1
            log.append(('ABCDEFG'[state], q))
            if len(log) > count:
                return log, 'limit'
            if state == 3:
                sep += 1
        e = tab[(state, s)]
        if e is None:
            return log, 'halt'
        tape[head], head, state = e[0], head + e[1], e[2]
    return log, 'cap'


def check73(rng):
    """Every command against the half-push system, and which cycles of four
    commands a register of four or eight cells gives."""
    tab = S.parse(FH73)
    compared, cycles = 0, set()
    for n in (4, 8):
        for reg in itertools.product((0, 1), repeat=n):
            for g in (0, 1):
                queue = [b for _ in range(50) for b in rng.choice(([1, 0, 1], [0, 1, 0, 1]))]
                log, _ = sweeps(tab, 0, list(reg), g, queue, 32)
                for (a, q), (_, nxt) in zip(log, log[1:]):
                    assert nxt == half(q, 1 if a == 'D' else 0), (reg, g)
                    compared += 1
                pat = tuple(1 if a == 'D' else 0 for a, _ in log)
                if all(pat[i] == pat[i % 4] for i in range(len(pat))):
                    cycles.add(pat[:4])
    return compared, len(cycles)


def check74(rng):
    """Groups pop^k, H, H: the two H arrive in different states, and from the
    second group of a run on the token is 1 0 1 exactly when an odd number of
    ones went."""
    tab = parse4(SEP74)
    found = {}
    for n in (4, 8):
        for reg in itertools.product((0, 1), repeat=n):
            for g in (0, 1):
                log, _ = sweeps(tab, 3, list(reg), g, [1, 0, 1] * 80, 40)
                pat = ''.join('P' if a == 'D' else 'H' for a, _ in log)
                for p in (4, 8):
                    if all(pat[i] == pat[i % p] for i in range(len(pat))):
                        found.setdefault(pat[:p], []).append((reg, g))
                        break
    groups = halts = 0
    for want in ('PPHH', 'PPPPPPHH', 'PHHPPPHH', 'PPPHHPHH'):
        for rot in {want[i:] + want[:i] for i in range(len(want))} & set(found):
            for reg, g in found[rot][:6]:
                for _ in range(40):
                    queue = [b for _ in range(60) for b in rng.choice(([1, 0, 1], [0, 1, 0, 1]))]
                    log, _ = sweeps(tab, 3, list(reg), g, queue, 48)
                    i, first = 0, True
                    while i < len(log) and not (log[i][0] == 'D' and (i == 0 or log[i - 1][0] != 'D')):
                        i += 1
                    while True:
                        j = i
                        while j < len(log) and log[j][0] == 'D':
                            j += 1
                        if j + 2 >= len(log):
                            break
                        chunk, before, after = log[i][1][:j - i], log[j][1], log[j + 2][1]
                        assert log[j][0] != log[j + 1][0]
                        if not first:
                            odd = chunk.count(1) % 2 == 1
                            assert after == before + ([1, 0, 1] if odd else [0, 1, 0, 1])
                            groups += 1
                        first, i = False, j + 2
    # six pops to a push: the queue runs out, and the pop that finds it empty halts
    drains = [(reg, g) for rot in found if rot.count('P') == 6 for reg, g in found[rot]][:8]
    for reg, g in drains:
        log, end = sweeps(tab, 3, list(reg), g, [1, 0, 1] * 3, 200)
        halts += end == 'halt' and log[-1] == ('D', [])
    return groups, halts, len(drains)


def main():
    rng = random.Random(13)
    print('pop^k, H, H against pop^k, push on bits:', identity(rng), 'groups, all equal')
    tally, used = check37(rng)
    print(f'T37PQ: {T37PQ}')
    print(f'    {dict(sorted(tally.items()))}; entries read {used} of 21')
    compared, cycles = check73(rng)
    print(f'FH73:  {FH73}')
    print(f'    {compared} commands compared, all equal; {cycles} of 16 cycles of four commands found')
    groups, halts, drains = check74(rng)
    print(f'SEP74: {SEP74}')
    print(f'    {groups} groups with the token by the ones that went; '
          f'{halts} of {drains} draining runs halt on the pop of the empty queue')


if __name__ == '__main__':
    main()
