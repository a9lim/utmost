"""A Turing machine that interprets a generalized Collatz function (GCF)
written on its tape (notes: ../../collatz-route.md, section 7).

GCF in normal form: g(m k + r) = A_r k + B_r, or halt if row r is a halt row.
Tape: blank, then rows 0 .. m-1, then `]`, then n in unary, then blank.

    row r   = |  u^A_r  ;  u^B_r        (a working row)
            = |  h                      (a halt row)

Symbols: _ | ! ; ? ] u x 1 k h (11).  `!` is the pointer on a row's `|`,
`?` the pointer on a row's `;`, `x` a consumed or marked cell, `1` a unit of
n, `k` a unit of the quotient.

Phase 1 (divmod) walks the pointer one row per unit of n, appending a `k` at
the right end at each wrap. Phase 2 copies the B block once, then the A block
once per `k`, appending `1`s at the right end, and resets the pointer to row 0.
The start is state WrapR on row 0's `|`.

    python3 gcfutm.py           # random GCFs and small FRACTRAN programs
"""
import random
import sys

SYM = '_|!;?]ux1kh'
S = {c: i for i, c in enumerate(SYM)}
R, L = 1, -1

# (state, symbol) -> (write, move, next); next None = halt
RULES = {}


def rule(state, syms, write, move, nxt):
    for c in syms:
        RULES[(state, c)] = (c if write is None else write, move, nxt)


# ---- phase 1: divmod ---------------------------------------------------------
rule('GoN', 'u;h|]xk', None, R, 'GoN')        # walk right to the first unit of n
rule('GoN', '1', 'x', L, 'Back')               # consume it
rule('GoN', '_', None, L, 'ToB')               # n used up: phase 2
rule('Back', 'x]|u;h', None, L, 'Back')        # back to the pointer
rule('Back', '!', '|', R, 'Adv')
rule('Adv', 'u;h', None, R, 'Adv')             # advance to the next row
rule('Adv', '|', '!', R, 'GoN')
rule('Adv', ']', None, R, 'GoEnd')             # no next row: wrap
rule('GoEnd', 'x1k', None, R, 'GoEnd')         # a wrap appends a k
rule('GoEnd', '_', 'k', L, 'Wrap')
rule('Wrap', 'k1x]|u;h', None, L, 'Wrap')      # to the left end
rule('Wrap', '_', None, R, 'WrapR')
rule('WrapR', '|', '!', R, 'GoN')              # pointer on row 0
# ---- phase 2: multiply ---------------------------------------------------------
rule('ToB', 'xk]|u;h', None, L, 'ToB')         # back to the pointer, B mode
rule('ToB', '!', '|', R, 'ToSemi')
rule('ToSemi', 'u', None, R, 'ToSemi')
rule('ToSemi', ';', '?', R, 'Find')
RULES[('ToSemi', 'h')] = None                  # the halt
rule('Find', 'x', None, R, 'Find')             # first unmarked unit of the block
rule('Find', 'u', 'x', R, 'Carry')
rule('Find', ';|]', None, L, 'RestA')          # block done
rule('Carry', 'ux;|]hk1', None, R, 'Carry')    # to the right end
rule('Carry', '_', '1', L, 'Ret2')
rule('Ret2', '1kx]|hu;', None, L, 'Ret2')      # back to the pointer
rule('Ret2', '!?', None, R, 'Find')
rule('RestA', 'x', 'u', L, 'RestA')            # restore the block
rule('RestA', '!', None, R, 'FindKR')
rule('RestA', '?', ';', L, 'ToBar')            # B block done: A mode
rule('ToBar', 'u', None, L, 'ToBar')
rule('ToBar', '|', '!', R, 'FindKR')
rule('FindKR', 'u;|]hx', None, R, 'FindKR')    # next k
rule('FindKR', 'k', 'x', L, 'Ret2')
rule('FindKR', '1_', None, L, 'BackSw')        # no k left
rule('BackSw', 'x]|u;h', None, L, 'BackSw')
rule('BackSw', '!', '|', L, 'Wrap')            # reset: pointer to row 0

STATES = ['WrapR', 'GoN', 'Back', 'Adv', 'GoEnd', 'Wrap', 'ToB', 'ToSemi',
          'Find', 'Carry', 'Ret2', 'RestA', 'ToBar', 'FindKR', 'BackSw']


def standard():
    """The table in the repository's standard format (start state A)."""
    digits = '0123456789abcdefghij'
    rows = []
    for q in STATES:
        row = ''
        for c in SYM:
            if (q, c) not in RULES:
                row += '---'
            elif RULES[(q, c)] is None:
                row += '---'
            else:
                w, mv, nx = RULES[(q, c)]
                row += digits[S[w]] + ('R' if mv == R else 'L') + chr(65 + STATES.index(nx))
        rows.append(row)
    return '_'.join(rows)


def encode(rows, n):
    """rows: list of (A, B) or None (halt row). Head on row 0's bar."""
    t = []
    for row in rows:
        t.append('|')
        if row is None:
            t.append('h')
        else:
            a, b = row
            t += ['u'] * a + [';'] + ['u'] * b
    t.append(']')
    t += ['1'] * n
    return t, 0


def gcf(rows, n):
    m = len(rows)
    row = rows[n % m]
    if row is None:
        return None
    a, b = row
    return a * (n // m) + b


def run_tm(rows, n, max_iter, cap=5 * 10 ** 7):
    """Run the machine; return the list of n seen at each start of phase 1
    and 'halt' / 'cap'. Also the set of entries read."""
    tape, head = encode(rows, n)
    tape = dict(enumerate(tape))
    state, used, seen = 'WrapR', set(), []
    for _ in range(cap):
        c = tape.get(head, '_')
        used.add((state, c))
        if (state == 'WrapR' and not seen) or (state, c) == ('BackSw', '!'):
            # the start, and each reset: n is the count of 1s on the tape
            seen.append(sum(1 for v in tape.values() if v == '1'))
            if len(seen) > max_iter:
                return seen, 'limit', used
        key = (state, c)
        if key not in RULES:
            return seen, f'undefined {key}', used
        act = RULES[key]
        if act is None:
            return seen, 'halt', used
        w, mv, state = act
        tape[head] = w
        head += mv
    return seen, 'cap', used


def check_random(trials=1000, seed=7):
    rng = random.Random(seed)
    stats = {'halt': 0, 'limit': 0}
    used_all = set()
    for _ in range(trials):
        m = rng.randint(1, 5)
        rows = []
        for _ in range(m):
            if rng.random() < 0.25:
                rows.append(None)
            else:
                rows.append((rng.randint(0, 2 * m + 1), rng.randint(0, 4)))
        n = rng.randint(0, 25)
        want = [n]
        x = n
        outcome = 'limit'
        for _ in range(6):
            x = gcf(rows, x)
            if x is None:
                outcome = 'halt'
                break
            if x > 400:
                break
            want.append(x)
        seen, verdict, used = run_tm(rows, n, len(want) + 1 if outcome == 'halt' else len(want))
        used_all |= used
        if outcome == 'halt':
            assert verdict == 'halt' and seen == want, (rows, n, seen, want, verdict)
        else:
            assert seen[:len(want)] == want, (rows, n, seen, want, verdict)
        stats[outcome] += 1
    defined = {k for k in RULES}
    print(f'random GCFs: {trials} agree ({stats["halt"]} halt, {stats["limit"]} run on);'
          f' entries read {len(used_all & defined)} of {len(defined)} defined;'
          f' never read: {sorted(defined - used_all)}')


# ---- FRACTRAN programs as GCFs --------------------------------------------------
def fractran_rows(fracs):
    from math import lcm
    m = 1
    for p, q in fracs:
        m = lcm(m, q)
    rows = []
    for r in range(m):
        for p, q in fracs:
            if r % q == 0:
                rows.append((m * p // q, r * p // q))
                break
        else:
            rows.append(None)
    return rows


def fractran(fracs, n, limit=10 ** 4):
    for _ in range(limit):
        for p, q in fracs:
            if n % q == 0:
                n = n * p // q
                break
        else:
            return n
    return None


def check_fractran():
    progs = {
        'add  [3/2]': ([(3, 2)], [2 ** a * 3 ** b for a in range(4) for b in range(3)]),
        'double [9/2]': ([(9, 2)], [2 ** a for a in range(4)]),
        'min-ish [5/6, 1/2, 1/3]': ([(5, 6), (1, 2), (1, 3)], [2 ** a * 3 ** b for a in range(3) for b in range(3)]),
    }
    for name, (fr, inputs) in progs.items():
        rows = fractran_rows(fr)
        for n in inputs:
            want = fractran(fr, n)
            seen, verdict, _ = run_tm(rows, n, 10 ** 4)
            assert verdict == 'halt' and seen[-1] == want, (name, n, seen, want, verdict)
        print(f'FRACTRAN {name}: modulus {len(rows)}, {len(inputs)} inputs halt with the right value')


if __name__ == '__main__':
    tab = standard()
    n_instr = sum(1 for v in RULES.values() if v is not None)
    print(f'{len(STATES)} states, {len(SYM)} symbols, {n_instr} instructions + 1 halt')
    print(tab)
    check_random()
    check_fractran()
