"""Two-state designs on the (2, 14) architecture, tried one at a time.
Notes: ../../../grill/recut-2-states.md.

    python3 d2.py NAME [trace-steps]
"""
import sys

from bench import Design, REG2, reg2_cells, load_g38

g38 = load_g38()
mu, prepare, expected = g38.mu, g38.prepare, g38.expected


def weight_ok(runs):
    n = sum(r + 1 for r in runs)
    return n & (n - 1) == 0


def skip_check(design, runs, word, limit=150, max_steps=3 * 10 ** 6):
    """Compare with Grill Tag through the skip-tag trace of g38.expected:
    the unread word at each machine dequeue is mu(Q) ++ [0]."""
    enc = design.encode(runs, word)
    if enc is None:
        return 'skip', 0, 0
    want, halts = expected(runs, word, limit)
    status, steps, words = design.run(enc[0], enc[1], max_steps, limit + 2)
    ctx = (design.name, runs, word)
    if halts:
        assert status == 'halt', ctx + ('reference halts, machine: ' + status, steps)
        assert words == want, ctx + ('trace differs', words[:5], want[:5])
        return 'halt', steps, len(want)
    assert status in ('steps', 'words'), ctx + ('reference runs on, machine: ' + status,)
    n = min(len(words), len(want))
    assert n > 0 and words[:n] == want[:n], ctx + ('trace differs', words[:5], want[:5])
    return 'run', steps, n


SMALL = [([0], []), ([0], [0]), ([0], [1]), ([1], [1]), ([3], [1]), ([1], [1, 1]),
         ([0, 2], [1, 0, 1]), ([1, 1], [0, 1, 1]), ([0, 1, 1, 2], [1, 1, 0, 1, 1, 0]),
         ([2, 0, 3, 1], [1, 1, 1]), ([7], [0, 1]), ([0, 0], [1, 0, 0, 1, 0]),
         ([1, 2, 0, 1], [0, 0, 1, 0, 1, 0])]


def quick(design, cases=SMALL, verbose=True):
    ok = 0
    for runs, word in cases:
        try:
            kind, steps, n = skip_check(design, runs, word, 80, 10 ** 6)
        except AssertionError as e:
            if verbose:
                print(f'  FAIL {design.name} {runs} {word}: {e.args[0][3:]}')
            return False
        ok += kind != 'skip'
    if verbose:
        m, n = design.cell()
        print(f'  {design.name}: ({m}, {n}), {design.entries()} entries, unused {design.unused()}; '
              f'{ok} small cases agree')
        print('  spec:', design.spec())
    return True


def read_iI(tape, head):
    out, i = [], head
    while i < len(tape) and tape[i] in 'iI':
        out.append('iI'.index(tape[i]))
        i += 1
    assert i == len(tape) or tape[i] == '_', ''.join(tape)
    return tuple(out)


# ---- D1: the (2, 14) with skip tag, no padding ---------------------------
# run n = 1^n 0 (then the register's spurious 1). Forms: idle (marks all >,
# word iI), blocked (last mark <), open (marks all >, word xX, o at the end).
D1_WORD = """
0 > -> < R 0
1 > -> < R 1
0 < -> > L 0        # command 0 on blocked: unblock (the spurious 1 dequeues)
1 < -> < L 0        # command 1 on blocked: nothing; also the stop's return
0 i -> a R 0        # after the dequeue of a 1: cross
0 I -> A R 0
1 i -> < L 0        # dequeue a 0: blocked
1 I -> < R 0        # dequeue a 1: cross, put o, come back open
0 a -> x L 0
0 A -> X L 0
1 a -> i L 1        # the stop's return: back to iI
1 A -> I L 1
0 x -> a R 0        # no inversion
0 X -> A R 0
1 x -> a R 1
1 X -> A R 1
0 _ -> o L 0
1 _ -> halt
1 o -> A R 0        # append a 1 before the o
0 o -> i L 1        # stop: the o becomes the 0
"""


def d1_cmds(runs):
    s = []
    for n in runs:
        s += [1] * n + [0]
    return s


def d1_encode(runs, word):
    if not weight_ok(runs):
        return None
    runs2, q = prepare(runs, word)
    tape = reg2_cells(d1_cmds(runs2)) + ['>'] + ['iI'[b] for b in mu(q) + [0]]
    return tape, tape.index('>')


D1 = Design('D1', ['1', '0'], ['_', 'o', '<', '>', 'i', 'I', 'a', 'A', 'x', 'X', 'e', 'p', 'P', 'q'],
            REG2 + D1_WORD, '1', d1_encode, {('1', 'i'), ('1', 'I'), ('1', '_')}, read_iI)

DESIGNS = {'D1': D1}



# ---- D6: armed head, zig-zag, 13 symbols, NO HALT ENTRY (near miss) -------
# Tape mu(Q), unlagged: a read 1 appends the 0, the run's ones append 1s.
D6_WORD = """
0 > -> < R 0
1 > -> < R 1
0 < -> > L 0
1 < -> < L 0        # blocked: ignore a 1; also the home run after arming
1 x -> a R 1        # cross in state 1
1 X -> A R 1
0 x -> i L 1        # arm (and one step of the zig-zag)
0 X -> I L 1
1 i -> < R 0        # read 0: consume, go and arm the next cell
1 I -> q R 0        # read 1: consume as q, zig-zag across, append 0
0 i -> a R 0        # zig-zag: cross the armed cell
0 I -> A R 0
0 a -> x L 0        # return
0 A -> X L 0
1 a -> a R 0        # zig-zag: bounce on the transit cell behind
1 A -> A R 0
1 q -> < R 0        # the consumed 1 becomes a passed mark and bounces
1 _ -> X L 0        # append 1 (rest form: the return starts left of it)
0 _ -> x L 0        # append 0
"""


def d6_encode(runs, word):
    if not weight_ok(runs):
        return None
    runs2, q = prepare(runs, word)
    t = mu(q)
    if not t:
        return None
    tape = reg2_cells(d1_cmds(runs2)) + ['>'] + ['iI'[t[0]]] + ['xX'[b] for b in t[1:]]
    return tape, tape.index('>')


def read_arm(tape, head):
    out = ['iI'.index(tape[head])]
    i = head + 1
    while i < len(tape) and tape[i] in 'xX':
        out.append('xX'.index(tape[i]))
        i += 1
    assert i == len(tape) or tape[i] == '_', ''.join(tape)
    return tuple(out)


D6 = Design('D6', ['1', '0'], ['_', '<', '>', 'i', 'I', 'a', 'A', 'x', 'X', 'e', 'p', 'P', 'q'],
            REG2 + D6_WORD, '1', d6_encode, {('1', 'i'), ('1', 'I')}, read_arm)
DESIGNS['D6'] = D6


def d6_expected(runs, word, limit):
    """mu(Q) at every Grill Tag step the machine does not skip; stop before
    a corner D6 gets wrong (Q empty, or a read 1 that is the last cell)."""
    runs2, q = prepare(runs, word)
    out, k = [], 0
    while len(out) < limit and q:
        t = mu(q)
        if t == [1] or t == [0]:
            break
        out.append(tuple(t))
        b = q.pop(0)
        if b:
            q += [0] + [1, 0] * runs2[k % len(runs2)]
            k += 1
            q.pop(0)
        k += 1
    return out


def d6_try(cases=SMALL, limit=80, verbose=True):
    ok = bad = 0
    for runs, word in cases:
        enc = D6.encode(runs, word)
        if enc is None:
            continue
        want = d6_expected(runs, word, limit)
        if not want:
            continue
        status, steps, words = D6.run(enc[0], enc[1], 10 ** 6, len(want) - 1)
        n = min(len(words), len(want))
        if words[:n] == want[:n] and n >= min(len(want), 3):
            ok += 1
        else:
            bad += 1
            if verbose:
                print('  D6 differs', runs, word, status, words[:4], want[:4])
    return ok, bad


if __name__ == '__main__' and len(sys.argv) > 1 and sys.argv[1] == 'D6':
    print('D6:', D6.cell(), D6.entries(), 'entries; unused', D6.unused())
    print('small cases (prefix of the trace, corners excluded): ok, bad =', d6_try())


if __name__ == '__main__' and (len(sys.argv) == 1 or sys.argv[1] != 'D6'):
    name = sys.argv[1] if len(sys.argv) > 1 else 'D1'
    d = DESIGNS[name]
    quick(d)
    if len(sys.argv) > 2:
        tape, head = d.encode([1, 1], [1])
        d.trace(tape, head, int(sys.argv[2]))
