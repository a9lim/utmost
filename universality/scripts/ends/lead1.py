"""Recut lead 1 at (2, 12): the word's 1-cells as register cells.

    python3 lead1.py

A two-state machine made of the (2, 13)'s register (5 entries), its mark
row (4 entries) and a far-end mark `e` with `(A, e) = (B, e) = e L A`. The
word between the mark row and `e` holds only 1-cells (`P` at rest, `p`
armed). With the blank as the far end instead (`(B, q) = q L A`), an
A arrival leaves the zig-zag's `q` unpaid and the machine runs away
(recut-2x12.md, "runs away"); `e` lets the zig-zag pay it.

The model checked against it, with f the flavours (p = 1) left to right:
  1-command: arrival in A iff parity(f) = 1; f -> prefixXOR(f);
  0-command: f -> f with f_1 toggled (state A bounces at the first 1-cell);
             on a word with no 1-cell it reaches the far end (logged `a`).
"""
import os
import random
import sys

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'grill', 'recut-2x12'))
from bench import Machine, REG, reg_cells  # noqa: E402

MARKS = """
0 > -> < R 0
1 > -> < R 1
0 < -> > L 0
1 < -> < L 0
0 e -> e L 0
1 e -> e L 0
"""
M = Machine('lead1', ['q', '<', '>', 'p', 'P', 'e'], REG + MARKS)


def model(cmds, f, count):
    f = list(f)
    arrivals, states = [], [tuple(f)]
    for t in range(count):
        c = cmds[t % len(cmds)]
        if c:
            a = sum(f) % 2
            acc, g = 0, []
            for x in f:
                acc ^= x
                g.append(acc)
            f = g
            arrivals.append('AB'[1 - a])
        elif f:
            f[0] ^= 1
        else:
            arrivals.append('a')       # a 0-command reaches the far end only on a word with no 1-cell
        states.append(tuple(f))
    return arrivals, states


def machine(cmds, f, count):
    """Run the machine; read the word's flavours at each exit from the
    register (the head reading the mark `>`), and the state of each arrival
    on the blank right of the word."""
    left = reg_cells(cmds)
    tape = left + ['>'] + ['pP'[1 - x] for x in f] + ['e']
    mark = len(left)
    head, state = mark, '1'
    states, arrivals, exits = [], [], []
    arrived = True
    steps = 0
    while len(states) < count and steps < 10 ** 6:
        if head < 0:
            tape[0:0] = ['q'] * 8
            head += 8
            mark += 8
        if head >= len(tape):
            tape.append('q')
        s = tape[head]
        if s == '>':
            arrived = False
            w = ''.join(tape[mark + 1:]).rstrip('q').rstrip('e')
            states.append(tuple(1 if c == 'p' else 0 for c in w))
            exits.append(int(state))
        if s == 'e' and not arrived:
            arrivals.append('AB'[int(state)] if exits[-1] else 'a')
            arrived = True
        d = M.delta[(state, s)]
        tape[head] = d[0]
        head += d[1]
        state = d[2]
        steps += 1
    return arrivals, states, exits


def main():
    rng = random.Random(1)
    agree = total = 0
    for _ in range(300):
        d = rng.randint(1, 4)
        cmds = [rng.randint(0, 1) for _ in range(1 << d)]
        f = [rng.randint(0, 1) for _ in range(rng.randint(0, 5))]
        ma, ms, ex = machine(cmds, f, 40)
        # the exits the machine took (register quirk: a 0-exit is followed
        # by a spurious 1-exit) are the model's command stream
        aa, as_ = model(ex, f, len(ex) - 1)
        total += 1
        n = min(len(ma), len(aa))
        ok = ms == as_ and ma[:n] == aa[:n] and abs(len(ma) - len(aa)) <= 1 and n > 0
        agree += ok
        if not ok:
            print('cmds', cmds, 'f', f, 'exits', ex[:12])
            print(' machine', ms[:6], ma[:8])
            print(' model  ', as_[:6], aa[:8])
            return
    print(f'{agree}/{total} random programs: flavours and arrivals = model, exit by exit')
    print()
    print('a run 1^3 0 0 (with the spurious 1 after each 0), four times:')
    for f in ([], [0], [1], [0, 0, 0], [1, 0, 0], [0, 0, 1], [1, 1, 0, 1]):
        stream = []
        for c in [1, 1, 1, 0, 0] * 4:
            stream += [c] if c else [0, 1]
        a, s = model(stream, f, len(stream))
        print(f'  f={str(f):14} arrivals', ''.join(a))


if __name__ == '__main__':
    main()
