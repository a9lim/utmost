#!/usr/bin/env python3
"""Integrate-differentiate queue (IDQ) tables at (5, 4) and the bench.

Notes: ../../5x4-architectures.md, section 1.

Symbols _ 0 1 x (digits 0 1 2 3). States A B R E Z (letters A B C D E).

    A B   leftward inclusive prefix XOR (A carry 0, B carry 1)
    R E   rightward difference map (R: previous old cell 0, E: 1)
    Z     cross the gap of x, turn the front cell into x, halt on blank

Tape at a turn (head on the blank right of the register, state R or E
about to turn):

    _  q[n-1] ... q[1] q[0]  x^j  r[N-1] ... r[1] r[0]  _

The register is the program written plainly: commands s_0 s_1 ... s_N
(period N + 1, even weight), r_j = s_(j+1). Command 0 (A at the gap) is
P: the sweep integrates the queue, the chain at the far end appends, and the
return differentiates, which pops the front. Command 1 (B at the gap) is D:
pop, halt on the empty queue.

Reference: P: p = parity(c); c <- (c + token(p))[1:]. D: c <- c[1:], halt
if c is empty.
"""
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


def make_spec(chain):
    """chain: dict with the A_ and B_ entries as strings, e.g. {'A': '1LB', 'B': '1RD'}."""
    A = chain['A'] + '1LA' + '2LB' + '3LA'
    B = chain['B'] + '2LB' + '1LA' + '3LE'
    R = '0LA' + '1RC' + '2RD' + '3RC'
    E = '0LA' + '2RC' + '1RD' + '3RC'
    Z = '---' + '3RC' + '3RC' + '3LE'
    return '_'.join([A, B, R, E, Z])


def tokens_of(chain):
    """Token appended by P for parity 0 and 1, computed from the chain by
    running the chain on a queue (abstractly). Returns (tok0, tok1)."""
    # Simulate the far end: cells T(c) end with parity p at index n-1.
    # We simulate with a tiny tape: [p] then blanks, head at the blank.
    out = []
    tab = parse(make_spec(chain))
    for p in (0, 1):
        # tape positions: index 0 = old back cell (value p after integration),
        # index 1.. = blanks (leftward on the real tape).
        cells = {0: 1 + p}
        pos, st = 1, p  # A = 0, B = 1
        steps = 0
        while st in (0, 1):
            e = tab[(st, cells.get(pos, 0))]
            cells[pos] = e[0]
            pos -= e[1]          # real L = +1 here (leftward = away from front)
            st = e[2]
            steps += 1
            if steps > 20:
                raise RuntimeError('chain loops')
        # now return state st (2 = R prev 0, 3 = E prev 1) at pos, moving
        # toward index 0 and beyond (front). Differentiate down to index 0.
        prev = 0 if st == 2 else 1
        hi = max(cells)
        final = dict(cells)
        for i in range(pos, -1, -1):
            v = cells[i] - 1
            assert v in (0, 1), (chain, p, cells)
            final[i] = 1 + (v ^ prev)
            prev = v
        # index 0 after differentiation = p xor old(1); this is the first
        # appended cell after the pop of the front (the shift).
        tok = [final[i] - 1 for i in range(0, hi + 1)]
        out.append(tok)
    return out[0], out[1]


def reference(cmd, c, tok):
    if cmd == 1:
        return None if not c else c[1:]
    p = sum(c) % 2
    return (c + tok[p])[1:]


def build(prog, q, gap=1, pad=4):
    N = len(prog) - 1
    r = [prog[j + 1] for j in range(N)]                 # r_j, j = 0 rightmost
    tape = [BL] * pad + [1 + b for b in reversed(q)] + [3] * gap + [1 + r[j] for j in reversed(range(N))] + [BL]
    return tape, len(tape) - 1


def view(tape, right, N):
    i = right - N - 1
    assert tape[i] == 3, 'no gap'
    while tape[i] == 3:
        i -= 1
    q = []
    while i >= 0 and tape[i] in (1, 2):
        q.append(tape[i] - 1)
        i -= 1
    assert all(v == BL for v in tape[:i + 1]), 'stray cells left of the queue'
    return q


def view_reg(tape, right, N):
    return [tape[right - 1 - j] - 1 for j in range(N)]


def run(spec, prog, q, tok, limit, cap=10 ** 6):
    tab = parse(spec)
    N = len(prog) - 1
    tape, right = build(prog, q)
    head, state = right, 2
    used = set()
    ref = list(q)
    want_halt = False
    k = 0
    steps = 0
    pad = 0
    while steps < cap:
        if head < 1:
            tape.insert(0, BL)
            head += 1
            right += 1
        if head >= len(tape):
            tape.append(BL)
        if head == right and state in (2, 3):
            if want_halt:
                return f'command {k}: no halt after a pop of the empty queue', used
            got = view(tape, right, N)
            if got != ref:
                return f'command {k}: tape {got} want {ref}', used
            reg = view_reg(tape, right, N)
            want_reg = [prog[(k + j + 1) % len(prog)] for j in range(N)]
            if reg != want_reg:
                return f'command {k}: register {reg} want {want_reg}', used
            if k >= limit:
                return 'agree, running', used
            cmd = prog[k % len(prog)]
            nxt = reference(cmd, ref, tok)
            k += 1
            if nxt is None:
                want_halt = True
            else:
                ref = nxt
        key = (state, tape[head])
        used.add(key)
        e = tab[key]
        if e is None:
            if want_halt:
                return 'agree, halt', used
            return f'halt at command {k}, entry {key}', used
        tape[head], head, state = e[0], head + e[1], e[2]
        steps += 1
    return 'cap', used


def random_prog(rng, n):
    while True:
        p = [rng.randint(0, 1) for _ in range(n)]
        if sum(p) % 2 == 0:
            return p


def check(spec, tok, trials=2000, seed=54, limit=120):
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


CHAINS = {
    # (ii): A_ -> a L B, B_ -> b R rho
    'ii-001': {'A': '1LB', 'B': '1RD'},   # a=0, b=0, rho=E
    'ii-010': {'A': '1LB', 'B': '2RC'},   # a=0, b=1, rho=R  (M64's chain)
    # (iii): B_ -> b L A, A_ -> a R rho
    'iii-011': {'A': '1RD', 'B': '2LA'},  # a=0, b=1, rho=E
}


def main():
    for name, chain in CHAINS.items():
        spec = make_spec(chain)
        tok = tokens_of(chain)
        tally, used, bad = check(spec, tok)
        print(f'{name}: {spec}')
        print(f'    tokens (tape bits) p=0 {tok[0]}  p=1 {tok[1]}')
        print(f'    {dict(sorted(tally.items()))}; {len(used)} entries read')
        for b in bad:
            print('    FAIL', b)


if __name__ == '__main__':
    main()
