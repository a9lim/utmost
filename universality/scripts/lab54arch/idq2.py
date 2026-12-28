#!/usr/bin/env python3
"""IDQ with an x after the register's right end, which frees E_.

Notes: ../../5x4-architectures.md, section 2.

Tape at a turn (head on the blank right of the end x, state R):

    _  q[n-1] ... q[0]  x^j  r[N-1] ... r[0]  x  _

Symbols _ 0 1 x (digits 0 1 2 3). States A B R E Z (letters A B C D E).
The chain at the far end may use A_, B_ and E_; R_ is the turn.

    python3 idq2.py search     # all A_ B_ E_, tokens of one P
    python3 idq2.py bench      # the tables in TABLES on the full bench
"""
import itertools
import random
import sys

BL = 0


def parse(spec):
    tab = {}
    for q, row in enumerate(spec.split('_')):
        for a in range(len(row) // 3):
            e = row[3 * a: 3 * a + 3]
            tab[(q, a)] = None if e == '---' else (int(e[0]), 1 if e[1] == 'R' else -1, ord(e[2]) - 65)
    return tab


def spec_of(a, b, e):
    A = a + '1LA' + '2LB' + '3LA'
    B = b + '2LB' + '1LA' + '3LE'
    R = '0LA' + '1RC' + '2RD' + '3RC'
    E = e + '2RC' + '1RD' + '3RC'
    Z = '---' + '3RC' + '3RC' + '3LE'
    return '_'.join([A, B, R, E, Z])


def build(prog, q, gap=1, pad=4):
    N = len(prog) - 1
    r = [prog[j + 1] for j in range(N)]
    tape = ([BL] * pad + [1 + b for b in reversed(q)] + [3] * gap
            + [1 + r[j] for j in reversed(range(N))] + [3, BL])
    return tape, len(tape) - 1


def view(tape, right, N):
    """Queue (front first) and register (r_0 first) at a turn."""
    assert tape[right - 1] == 3, 'no end x'
    reg = [tape[right - 2 - j] - 1 for j in range(N)]
    i = right - N - 2
    assert tape[i] == 3, 'no gap'
    while tape[i] == 3:
        i -= 1
    q = []
    while i >= 0 and tape[i] in (1, 2):
        q.append(tape[i] - 1)
        i -= 1
    assert all(v == BL for v in tape[:i + 1]), 'stray cells left of the queue'
    return q, reg


def step_until_turn(tab, tape, head, right, state, cap):
    """Run from a turn to the next turn. Returns (tape, head, right, state, steps) or a string."""
    steps = 0
    started = False
    used = set()
    while steps < cap:
        if head < 1:
            tape.insert(0, BL)
            head += 1
            right += 1
        if head >= len(tape):
            tape.append(BL)
        if head == right and state == 2:
            if started:
                return tape, head, right, state, steps, used
            started = True
        key = (state, tape[head])
        used.add(key)
        e = tab[key]
        if e is None:
            return 'halt', used
        tape[head], head, state = e[0], head + e[1], e[2]
        steps += 1
    return 'cap', used


def one_p(tab, q):
    prog = [0, 1, 1]
    tape, right = build(prog, q)
    res = step_until_turn(tab, tape, right, right, 2, 4000)
    if isinstance(res[0], str):
        return res[0]
    tape, head, right = res[0], res[1], res[2]
    try:
        return view(tape, right, 2)[0]
    except AssertionError:
        return 'bad tape'


def tokens(spec, queues):
    tab = parse(spec)
    tok = {}
    for q in queues:
        got = one_p(tab, q)
        if not isinstance(got, list):
            return None
        p = sum(q) % 2
        if q:
            if got[:len(q) - 1] != q[1:]:
                return None
            t = tuple(got[len(q) - 1:])
            if tok.setdefault(p, t) != t:
                return None
        else:
            tok['e'] = tuple(got)
    if 0 not in tok or 1 not in tok:
        return None
    return tok[0], tok[1], tok.get('e')


def search():
    rng = random.Random(1)
    queues = [[]] + [[rng.randint(0, 1) for _ in range(rng.randint(1, 9))] for _ in range(40)]
    ents = [f'{w}{d}{s}' for w in '0123' for d in 'LR' for s in 'ABCDE']
    found = {}
    for a, b, e in itertools.product(ents, ents, ents):
        t = tokens(spec_of(a, b, e), queues)
        if t is None:
            continue
        found.setdefault((t[0], t[1]), []).append((a, b, e, t[2]))
    lens = {}
    for (t0, t1), lst in found.items():
        lens.setdefault((len(t0), len(t1)), []).append((t0, t1, len(lst), lst[0]))
    for L in sorted(lens):
        print(L, len(lens[L]))
    for L in [(3, 4), (4, 3)]:
        for row in sorted(lens.get(L, [])):
            print(' ', L, row)


def reference(cmd, c, tok):
    if cmd == 1:
        return None if not c else c[1:]
    p = sum(c) % 2
    return (c + list(tok[p]))[1:]


def run(spec, prog, q, tok, limit, cap=10 ** 6):
    tab = parse(spec)
    N = len(prog) - 1
    tape, right = build(prog, q)
    head, state = right, 2
    ref, want_halt, k, used = list(q), False, 0, set()
    while True:
        got, reg = view(tape, right, N)
        if got != ref:
            return f'command {k}: tape {got} want {ref}', used
        want_reg = [prog[(k + j + 1) % len(prog)] for j in range(N)]
        if reg != want_reg:
            return f'command {k}: register {reg} want {want_reg}', used
        if k >= limit:
            return 'agree, running', used
        nxt = reference(prog[k % len(prog)], ref, tok)
        k += 1
        res = step_until_turn(parse(spec) if False else tab, tape, head, right, state, cap)
        used |= res[-1]
        if res[0] == 'halt':
            return ('agree, halt' if nxt is None else f'halt at command {k}'), used
        if isinstance(res[0], str):
            return res[0], used
        if nxt is None:
            return f'command {k}: no halt after a pop of the empty queue', used
        tape, head, right, state = res[0], res[1], res[2], res[3]
        ref = nxt


def random_prog(rng, n):
    while True:
        p = [rng.randint(0, 1) for _ in range(n)]
        if sum(p) % 2 == 0:
            return p


def bench(spec, tok, trials=2000, seed=54, limit=120):
    rng = random.Random(seed)
    tally, used, bad = {}, set(), []
    for _ in range(trials):
        prog = random_prog(rng, rng.randint(2, 24))
        q = [rng.randint(0, 1) for _ in range(rng.randint(0, 12))]
        v, u = run(spec, prog, q, tok, limit)
        used |= u
        key = v if v.startswith('agree') else 'FAIL'
        tally[key] = tally.get(key, 0) + 1
        if key == 'FAIL' and len(bad) < 3:
            bad.append((prog, q, v))
    return tally, used, bad


TABLES = {}


def main():
    if sys.argv[1:] == ['search']:
        search()
    else:
        for name, (spec, tok) in TABLES.items():
            tally, used, bad = bench(spec, tok)
            print(f'{name}: {spec}\n    tokens {tok}\n    {dict(sorted(tally.items()))}; {len(used)} entries read')
            for b in bad:
                print('    FAIL', b)


if __name__ == '__main__':
    main()
