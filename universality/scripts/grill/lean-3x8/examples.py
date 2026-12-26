"""Numbers for the examples of lean/Universality/M3N8.lean.

Self-contained: the table is read from the spec string, the register is
`enc` of lean/Universality/M2N14/Register.lean (and checked against direct
prefix-XOR sweeps), the tape is the direct encoding

    _  enc e (cmds runs)  S  (mu w ++ [0]) in s/t  W        head on the blank, state A

with `cmds runs` = for each run n, `1 0^n`. A step count includes the
halting step (as `run` in lean/Utmost/TM.lean counts).

    python3 examples.py
"""
SPEC = "0RB1LA2LA5LA6LA3LA4LA---_7LA1RB2RC5RB6RB5LA4RB6RB_---2RC1RB5RC6RC5RA3RC5RB"
BL, Z, O, s_, t_, S_, T_, W_ = range(8)


def parse(spec):
    tab = {}
    for q, row in enumerate(spec.split('_')):
        assert len(row) == 24
        for a in range(8):
            e = row[3 * a: 3 * a + 3]
            tab[(q, a)] = None if e == '---' else (int(e[0]), 1 if e[1] == 'R' else -1, 'ABC'.index(e[2]))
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
        out += [1] + [0] * n
    return out


def lg(b):
    n = 0
    while 2 ** n < b:
        n += 1
    return n


def mu(w):
    out, i = [], 0
    while i < len(w):
        out.append(w[i])
        if w[i]:
            i += 1
        i += 1
    return out


def spaced(w):
    i = 0
    while i < len(w):
        if w[i]:
            if i + 1 >= len(w) or w[i + 1]:
                return False
            i += 1
        i += 1
    return True


def encode(runs, word):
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
    return [BL] + [Z + b for b in reg] + [S_] + [s_ + b for b in mu(word) + [0]] + [W_]


def run(tape, max_steps):
    """Steps to the halt, the halting step included; None if not within max_steps."""
    tape = list(tape)
    head, q = 0, 0
    for step in range(1, max_steps + 1):
        assert head >= 0
        if head == len(tape):
            tape.append(BL)
        e = TAB[(q, tape[head])]
        if e is None:
            assert (q, tape[head]) == (0, W_)
            return step
        tape[head], head, q = e[0], head + e[1], e[2]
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
    for runs, word in [([0], []), ([0], [0]), ([0], [1, 0]), ([1], [1, 0]), ([3], [1, 0]),
                       ([0, 2], [1, 0, 0]), ([1, 1], [0, 1, 0]), ([0, 1, 1, 2], [1, 0, 1, 0, 0]),
                       ([1, 0, 0], [1, 0, 0, 0]), ([2, 0, 1, 1], [1, 0, 1, 0, 1, 0]), ([7], [0, 1, 0])]:
        assert spaced(word)
        tape = encode(runs, word)
        print(runs, word, 'tape', tape, 'grill empties at step', grill_halts(runs, word, 400),
              'machine halts after', run(tape, 10 ** 6))
