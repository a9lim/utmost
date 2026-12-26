"""Numbers for the examples of lean/Universality/M8N3.lean.

Self-contained: the table is read from the spec string, the register is
`enc` of lean/Universality/M2N14/Register.lean, laid on the tape mirrored
(its first cell next to the separator) and checked against direct leftward
XOR sweeps, and the tape is the direct encoding

    _  reverse (enc e (cmds runs))  _  (w ++ [0]) inverted      head on the last register cell, state A

with `cmds runs` = for each run n, `0^n 1`, and a Grill Tag 1 written as
tape `0` (symbol 1), a Grill Tag 0 as tape `1` (symbol 2). A step count
includes the halting step (as `run` in lean/Utmost/TM.lean counts).

    python3 examples.py
"""
SPEC = "0RC1LA2LB_0RD2LB1LA_0RE1RC2RC_1RF1RD2RD_---1RD2LH_2LH0RG0RH_2LH1RG2RG_0LA1LH2LH"
BL, T0, T1 = range(3)


def parse(spec):
    tab = {}
    for q, row in enumerate(spec.split('_')):
        assert len(row) == 9
        for a in range(3):
            e = row[3 * a: 3 * a + 3]
            tab[(q, a)] = None if e == '---' else (int(e[0]), 1 if e[1] == 'R' else -1, 'ABCDEFGH'.index(e[2]))
    return tab


TAB = parse(SPEC)


def enc(n, s):
    if n == 0:
        return list(s)
    h = 2 ** (n - 1)
    a, b = s[:h], s[h:]
    return enc(n - 1, [x ^ y for x, y in zip(a, b)]) + enc(n - 1, b)


def cmds(runs):
    out = []
    for n in runs:
        out += [0] * n + [1]
    return out


def lg(b):
    n = 0
    while 2 ** n < b:
        n += 1
    return n


def encode(runs, word):
    """(left of the head nearest first, head, right of the head)."""
    c = cmds(runs)
    e = lg(len(c))
    assert 2 ** e == len(c), 'weight is not a power of two'
    reg = enc(e, c)
    x = list(reg)
    for t in range(2 * len(c)):          # the register gives out cmds again and again
        acc = 0
        for i in range(len(x)):
            acc ^= x[i]
            x[i] = acc
        assert x[-1] == c[t % len(c)]
    left = [T0 + b for b in reg] + [BL]
    right = [BL] + [T1 - b for b in list(word) + [0]]
    return left[1:], left[0], right


def run(left, head, right, max_steps):
    """Steps to the halt, the halting step included; None if not within max_steps."""
    tape = list(reversed(left)) + [head] + list(right)
    pos, q = len(left), 0
    for step in range(1, max_steps + 1):
        assert pos >= 0
        if pos == len(tape):
            tape.append(BL)
        e = TAB[(q, tape[pos])]
        if e is None:
            assert (q, tape[pos]) == (4, BL)
            return step
        tape[pos], pos, q = e[0], pos + e[1], e[2]
    return None


def grill_halts(runs, word, limit):
    q, p = list(word), 0
    for k in range(limit):
        if not q:
            return k
        b = q.pop(0)
        if b:
            q += [0] + [1, 0] * runs[p % len(runs)]
        p += 1
    return None


if __name__ == '__main__':
    for runs, word in [([0], []), ([0], [0]), ([0], [1]), ([0], [1, 0]), ([1], [1, 0]), ([3], [1, 0]),
                       ([0, 2], [1, 0, 0]), ([1, 1], [0, 1, 0]), ([0, 1, 1, 2], [1, 0, 1, 0, 0]),
                       ([1, 0, 0], [1, 0, 0, 0]), ([1, 0, 0], [1, 1, 0]), ([2, 0, 1, 1], [1, 0, 1, 0, 1, 0]),
                       ([7], [0, 1, 0])]:
        left, head, right = encode(runs, word)
        print(runs, word, 'left', left, 'head', head, 'right', right, 'grill empties at step',
              grill_halts(runs, word, 400), 'machine halts after', run(left, head, right, 10 ** 6))
