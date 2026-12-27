"""The pair-coded part of System Z (notes: section 6, "Z2").

Code a bit of a cyclic-tag-like system as one cell `1` or two cells `0 0`,
and give Z the program `a_0, 2 b_0, a_1, 2 b_1, ...` with every `a_p` even.
Then Z runs:

    read x at position p (mod m):  x = 1 appends 1^(a_p) 0^(b_p)
                                   x = 0 appends 0^(a_p / 2 + b_p)
    p += 1

    python3 z2.py       # checks this against z_ref on random systems
"""
import random

from z45 import z_ref, Z45, encodable, agree


def z2_ref(prods, word, limit):
    """Queues (in bits of the coded system) before each read."""
    q = list(word)
    m = len(prods)
    p = 0
    out = []
    while len(out) < limit and q:
        out.append(tuple(q))
        x = q.pop(0)
        a, b = prods[p % m]
        q += [1] * a + [0] * b if x else [0] * (a // 2 + b)
        p += 1
    return out


def code(bits):
    out = []
    for x in bits:
        out += [1] if x else [0, 0]
    return out


if __name__ == '__main__':
    rng = random.Random(2)
    ok = machine = 0
    for trial in range(400):
        m = rng.randint(1, 5)
        prods = [(2 * rng.randint(0, 2), rng.randint(0, 2)) for _ in range(m)]
        word = [rng.randint(0, 1) for _ in range(rng.randint(1, 6))]
        runs = []
        for a, b in prods:
            runs += [a, 2 * b]
        want = z2_ref(prods, word, 40)
        seq, halted = z_ref(runs, code(word), 400)
        # pick out of Z's removals those that start a coded bit
        got = []
        at = 0
        for w in want:
            if at >= len(seq):
                break
            got.append(seq[at])
            at += 1 if w[0] else 2
        n = min(len(got), len(want))
        if halted and n < len(want):
            want = want[:n]
        assert [tuple(code(w)) for w in want[:n]] == got[:n], (prods, word)
        ok += 1
        if encodable(runs):
            agree(Z45, z_ref, runs, code(word), 40, 3 * 10 ** 5)
            machine += 1
    print('Z2 agrees with System Z on', ok, 'random systems;',
          machine, 'of them also run on the table (weight a power of two)')
