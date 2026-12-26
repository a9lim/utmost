"""Bench for the few-symbol recut (notes: ../../../grill/recut-few-symbols.md).

Built on ../recut-45/harness.py (Design, Grill Tag reference, register) and
../recut-3/g38.py (the (3, 8) machine, `mu`, `prepare`, `expected`).

    python3 bench.py            # self-check: G38 on small cases

A design here supplies `encode(runs, word) -> (tape, head) | None`, a `watch`
set and `read(tape, head)`; `skip_check` compares it with the skip-tag trace
that Grill Tag itself dictates (`g38.expected`): the machine's queue at each
of its dequeues is mu(Q) ++ [0].
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'recut-3'))
sys.path.insert(0, os.path.join(HERE, '..', 'recut-45'))

from harness import Design, grill_steps, register, xor_encode, xor_outputs  # noqa: E402,F401

# g38.py does `from bench import Design, REG, register`; when this file is the
# module called `bench`, it has to supply the three-state register too.
REG = """
L 0 -> 0 L L
L 1 -> 1 L L
L _ -> _ R R0
R0 0 -> 0 R R0
R0 1 -> 1 R R1
R1 0 -> 1 R R1
R1 1 -> 0 R R0
"""

from g38 import G38, mu, prepare, expected, commands, encodable            # noqa: E402,F401
import g38                                                                # noqa: E402

SMALL = [([0], []), ([0], [0]), ([0], [1]), ([1], [1]), ([3], [1]), ([1], [1, 1]),
         ([0, 2], [1, 0, 1]), ([1, 1], [0, 1, 1]), ([0, 1, 1, 2], [1, 1, 0, 1, 1, 0]),
         ([2, 0, 3, 1], [1, 1, 1]), ([7], [0, 1])]


def skip_check(design, runs, word, limit=120, max_steps=3 * 10 ** 6, want_fn=expected):
    """One system against the skip-tag trace. ('halt'|'run'|'skip', steps, n)."""
    enc = design.encode(runs, word)
    if enc is None:
        return 'skip', 0, 0
    want, halts = want_fn(runs, word, limit)
    status, steps, words = design.run(enc[0], enc[1], max_steps, limit + 2)
    ctx = (runs, word)
    if halts:
        assert status == 'halt', ctx + ('reference halts, machine: ' + status, steps)
        assert words == want, ctx + ('trace differs', words[:4], want[:4])
        return 'halt', steps, len(want)
    assert status in ('steps', 'words'), ctx + ('reference runs on, machine: ' + status,)
    n = min(len(words), len(want))
    assert n > 0 and words[:n] == want[:n], ctx + ('trace differs', words[:4], want[:4])
    return 'run', steps, n


def quick(design, cases=None, limit=80, max_steps=10 ** 6, verbose=True, want_fn=expected):
    ok = 0
    for runs, word in (cases or SMALL):
        try:
            kind, steps, n = skip_check(design, runs, word, limit, max_steps, want_fn)
        except AssertionError as e:
            if verbose:
                print(f'  FAIL {design.name} {runs} {word}: {e.args[0][2:]}')
            return False
        ok += kind != 'skip'
    if verbose:
        m, n = design.cell()
        print(f'  {design.name}: ({m}, {n}), {design.entries()} entries; {ok} small cases agree')
    return True


def spec(design):
    """The table in the repository's format (the harness stops at 8 states)."""
    digits = '0123456789abcdefghij'
    letters = 'ABCDEFGHIJKLMNOPQRSTUVWXY'
    rows = []
    for q in design.states:
        row = ''
        for s in design.symbols:
            d = design.delta.get((q, s))
            if d is None:
                row += '---'
            else:
                row += (digits[design.symbols.index(d[0])] + ('L' if d[1] < 0 else 'R')
                        + letters[design.states.index(d[2])])
        rows.append(row)
    return '_'.join(rows)


def show(design, runs, word, steps=400, every=None):
    tape, head = design.encode(runs, word)
    design.trace(tape, head, steps, every)


if __name__ == '__main__':
    print('G38 spec:', G38.spec())
    assert G38.spec() == '0RB1LA2LA5LA6LA3LA4LA---_7LA1RB2RC5RB6RB5LA4RB6RB_---2RC1RB5RC6RC5RA3RC5RB'
    assert quick(G38)
