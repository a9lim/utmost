"""A second check of the (8, 3) machine that shares nothing with test.py but
the table string: the repository's Rust engine runs the machine, the Grill
Tag reference and the register solver are written again here, and the start
is a different one (head on the blank left of the tape, as for the (3, 8)).

    python3 indep.py           # about ten seconds

Start: state A (= L0) on the blank left of the register. L0 turns there as
if a command 0 had come out, so the tape gets one more cell in front of the
queue, a 0 (tape `1`), on which a command 0 does nothing; the register then
puts out the command string rotated by one, starting with the 1 that ends
the last run, which moves on from that cell to the first cell of the word.

    tape    _ GER _ 1 (word ++ [0], inverted)      digits: _ = 0, `0` = 1, `1` = 2

Checked: the Rust engine halts exactly when Grill Tag (my own loop here)
empties the word, and when it halts the number of non-blank cells left is
what the simulation predicts (register + one garbage 0 per cell read).
"""
import random
import subprocess

SPEC = '0RC1LA2LB_0RD2LB1LA_0RE1RC2RC_1RF1RD2RD_---1RD2LH_2LH0RG0RH_2LH1RG2RG_0LA1LH2LH'


def grill(runs, word, limit):
    """Number of steps until the word is empty, or None after `limit`."""
    q, k = list(word), 0
    while q:
        if k >= limit:
            return None
        b = q.pop(0)
        if b:
            q.append(0)
            for _ in range(runs[k % len(runs)]):
                q += [1, 0]
        k += 1
    return k


def outputs(reg, count):
    """Sweep the register `count` times; each sweep replaces every cell by
    the XOR of itself and all cells before it and puts out the last one."""
    reg, out = list(reg), []
    for _ in range(count):
        acc = 0
        for i in range(len(reg)):
            acc ^= reg[i]
            reg[i] = acc
        out.append(acc)
    return out


def solve_register(stream):
    """Register whose first len(stream) outputs are `stream`: the map is
    linear over GF(2), so run it on the unit vectors and eliminate."""
    n = len(stream)
    cols = [outputs([int(i == j) for i in range(n)], n) for j in range(n)]
    rows = [[cols[j][t] for j in range(n)] + [stream[t]] for t in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if rows[r][c])
        rows[c], rows[p] = rows[p], rows[c]
        for r in range(n):
            if r != c and rows[r][c]:
                rows[r] = [a ^ b for a, b in zip(rows[r], rows[c])]
    reg = [rows[i][n] for i in range(n)]
    assert outputs(reg, 3 * n) == stream * 3
    return reg


def tape_string(runs, word):
    cmds = []
    for n in runs:
        cmds += [0] * n + [1]
    stream = cmds[-1:] + cmds[:-1]
    reg = solve_register(stream)          # swept from the right, so written reversed
    cells = [0] + [1 + c for c in reversed(reg)] + [0, 2] + [2 - b for b in list(word) + [0]]
    return ''.join(str(c) for c in cells), len(reg)


def rust(tape, max_steps):
    out = subprocess.run(['cargo', 'run', '--release', '-q', '--', 'run', SPEC, '--tape', tape,
                          '--max-steps', str(max_steps)], capture_output=True, text=True,
                         cwd='../../../..')
    assert out.returncode == 0, out.stderr
    return out.stdout.strip()


def program(rng):
    runs = [rng.choice([0, 0, 0, 1, 1, 2, 3]) for _ in range(rng.randint(1, 7))]
    total = sum(r + 1 for r in runs)
    size = 1
    while size < total:
        size *= 2
    runs[rng.randrange(len(runs))] += size - total
    return runs


if __name__ == '__main__':
    rng = random.Random(2026)
    cases = [([0], []), ([0], [0]), ([0], [1, 0]), ([1], [1, 0]), ([0, 0, 0, 0], [1, 0] * 4),
             ([0, 1, 1, 2], [1, 0, 1, 0, 0, 1, 0, 1, 0, 0]), ([0], [1, 1, 1])]
    while len(cases) < 120:
        runs = program(rng)
        n = rng.randint(0, 9)
        if rng.random() < 0.5:
            word = [rng.randint(0, 1) for _ in range(n)]
        else:
            word = []
            while len(word) < n:
                word += [1, 0] if rng.random() < 0.4 else [0]
        cases.append((runs, word))
    nh = nr = 0
    for runs, word in cases:
        steps = grill(runs, word, 400)
        tape, nreg = tape_string(runs, word)
        res = rust(tape, 3 * 10 ** 6 if steps is not None else 3 * 10 ** 5)
        if steps is None:
            assert res.startswith('TIMEOUT'), (runs, word, res)
            nr += 1
        else:
            assert res.startswith('HALT'), (runs, word, res)
            # left on the tape: the register, and a garbage 0 for the separator of
            # each move: the cell in front, the `steps` cells read, the late 0
            nonzero = int(res.split('nonzero=')[1])
            assert nonzero == nreg + steps + 2, (runs, word, res, nreg, steps)
            nh += 1
    print(f'{len(cases)} systems on the Rust engine: {nh} halt where Grill Tag empties the word, '
          f'with the predicted cells left; {nr} still running where Grill Tag is (400 steps)')
