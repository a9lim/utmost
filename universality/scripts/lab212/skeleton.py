"""The T0-prep architecture of 2x12-parity.md sections 1-2, as a two-state
table, run against upstream's parity queue.

Not a (2, 12) candidate: it spends 15 symbols (13 for the floor of section
2, plus the helpers Y and Z that write a token). It checks that the
mechanism the notes argue from does what they say: pops by a lone state-1
trip at a stop form, pushes by T0 (stop -> cross) and its spurious T1
(count, append, back to stop form), the halt on a pop of the empty queue.

    python3 skeleton.py [trials]
"""
import random
import sys

from core import REG, Machine, Run, random_groups, pq_step, reg_cells

SYMS = 'q p P g h i I x X a A e f Y Z'.split()

RULES = REG + """
# gap of popped cells: crossed right in either state, back in state 0
0 g -> h R 0
1 g -> h R 1
0 h -> g L 0
1 h -> g L 0
# stop form (i = w1, I = w01): pop by state 1, T0 crosses
1 i -> g L 0
1 I -> i L 0
0 i -> a R 0
0 I -> A R 0
# cross form: both states, state flips on w01
0 x -> a R 0
1 x -> a R 1
0 X -> A R 1
1 X -> A R 0
# transit: T0 comes back in state 0 (-> cross), T1 in state 1 (-> stop)
0 a -> x L 0
0 A -> X L 0
1 a -> i L 1
1 A -> I L 1
# far end: T0 marks e -> f; the halt; the push appends by arrival state
0 e -> f L 0
1 e -> halt
1 f -> x R 1
0 f -> Z R 1
1 q -> Y L 1
1 Y -> X R 1
0 Y -> e L 1
1 Z -> A R 1
"""


def words(bits):
    out, i = [], 0
    while i < len(bits):
        if bits[i] == 1:
            out.append('i')
            i += 1
        else:
            assert bits[i + 1] == 1
            out.append('I')
            i += 2
    return out


def unwords(cells):
    out = []
    for c in cells:
        out += [1] if c == 'i' else [0, 1]
    return out


def good_queue(rng, n):
    while True:
        q = []
        for _ in range(n):
            q += [1] if rng.random() < 0.5 else [0, 1]
        if q.count(0) % 2 == 1:
            return q


def trial(m, rng, max_cmds=300, max_steps=3_000_000):
    d = rng.randint(2, 5)
    prog = random_groups(rng, d, kmax=4)
    q = good_queue(rng, rng.randint(1, 6))
    reg = reg_cells([1 if c == 'D' else 0 for c in prog])
    gap0 = 1
    tape = reg + ['g'] * gap0 + words(q) + ['e']
    rend = len(reg) - 1                 # the register's last cell
    # start as if a trip had just come home: state 0 on the register's last
    # cell; the next exit is the program's first command
    r = Run(m, tape, rend, '0')
    prev_state_exit = None
    cmd = 0
    compared = 0
    while r.steps < max_steps and cmd < max_cmds:
        before = r.pos
        if not r.step():
            break
        if before == rend and r.pos == rend + 1:
            spurious = prev_state_exit == '0' and r.state == '1'
            prev_state_exit = r.state
            if spurious:
                continue
            # a command starts: the queue on tape must be all stop form
            lo = rend + 1
            while r.read(lo) in 'gh':
                lo += 1
            cells, j = [], lo
            while r.read(j) in ('i', 'I', 'x', 'X', 'a', 'A'):
                cells.append(r.read(j))
                j += 1
            assert r.read(j) == 'e', (r.read(j), r.show(rend, j + 2))
            assert all(c in 'iI' for c in cells), cells
            assert unwords(cells) == q, (cmd, unwords(cells), q)
            compared += 1
            c = prog[cmd % len(prog)]
            want = 1 if c == 'D' else 0
            assert r.state == str(want), (cmd, c, r.state)
            q2 = pq_step(c, q)
            if q2 is None:
                # the reference halts here; the machine must halt on this trip
                # ... on this very trip, before the head is back out
                lim = r.steps + 10 * max(len(r.t), 1000)
                while r.steps < lim:
                    b = r.pos
                    if not r.step():
                        break
                    if b == rend and r.pos == rend + 1:
                        return ('late', cmd), compared, r.used
                return ('halt' if r.halted else ('undef', r.undef)), compared, r.used
            q = q2
            cmd += 1
    if r.halted:
        return ('early halt', cmd), compared, r.used
    if r.undef:
        return ('undef', r.undef), compared, r.used
    return 'limit', compared, r.used


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    m = Machine(SYMS, RULES, start='1')
    print('symbols', len(SYMS), 'entries', m.entries(), 'spec', m.spec())
    rng = random.Random(212)
    tally, comps, used = {}, 0, set()
    for _ in range(n):
        out, c, u = trial(m, rng)
        key = out if isinstance(out, str) else out[0]
        tally[key] = tally.get(key, 0) + 1
        if not isinstance(out, str):
            print('  ', out)
        comps += c
        used |= u
    print('tally', tally, 'queues compared', comps,
          'entries used', len(used), 'of', m.entries())


if __name__ == '__main__':
    main()
