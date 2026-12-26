"""A probe, not a design: the reversed register can walk left one cell a sweep
at no cost in entries (notes: recut-4-5-inv.md, 7). Each sweep entry writes
the XOR so far *before* the cell instead of after, and the turn writes the
last bit on the blank. The contents and the command stream are the plain
register's; a 0 is left behind at the right end.

    python3 walk.py
"""
import random

from bench import Design, register

WALK = """
L0 0 -> 0 L L0
L0 1 -> 0 L L1
L1 0 -> 1 L L1
L1 1 -> 1 L L0
L0 _ -> 0 R R0
L1 _ -> 1 R R1
R0 0 -> 0 R R0
R0 1 -> 1 R R0
R1 0 -> 0 R R1
R1 1 -> 1 R R1
R0 _ -> _ L L0      # right end: note the command, start the next sweep
R1 _ -> _ L L0
"""

if __name__ == '__main__':
    rng = random.Random(7)
    for m in (1, 2, 4, 8, 16):
        cmds = [rng.randint(0, 1) for _ in range(m)]
        reg = register(cmds)
        pad = 3 * m + 2
        tape = ['_'] * pad + [str(c) for c in reversed(reg)]
        d = Design('WALK', ['L0', 'L1', 'R0', 'R1'], ['_', '0', '1'], WALK, 'L0',
                   lambda r, w: None, {('R0', '_'), ('R1', '_')}, lambda t, h: ())
        # run by hand to collect the state at each arrival on the right blank
        state, head, out = 'L0', len(tape) - 1, []
        tape = list(tape) + ['_']
        while len(out) < 3 * m:
            if (state, tape[head]) in d.watch:
                out.append(int(state[1]))
            w, mv, state = d.delta[(state, tape[head])]
            tape[head] = w
            head += mv
        assert out == (cmds * 3), (cmds, out)
        print(m, 'commands: stream agrees for three periods; tape now',
              ''.join(tape).strip('_')[:40])
