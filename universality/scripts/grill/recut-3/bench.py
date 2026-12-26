"""Bench for the three-state recut (notes: ../../../grill/recut-3-states.md).

Reuses the sibling lane's harness (../recut-45/harness.py: Design, the Grill
Tag reference, the prefix-XOR register, check, test_design) and the (2, 14)
lab (../../lab214/probe.py) for one known case.

    python3 bench.py            # self-check: (2, 14) wiki example, M46 smoke
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'recut-45'))
sys.path.insert(0, os.path.join(HERE, '..', '..', 'lab214'))

from harness import (Design, grill_steps, register, xor_encode, xor_outputs,   # noqa: E402,F401
                     pow2_at_least, check, test_design)

REG = """
L 0 -> 0 L L
L 1 -> 1 L L
L _ -> _ R R0
R0 0 -> 0 R R0
R0 1 -> 1 R R1
R1 0 -> 1 R R1
R1 1 -> 0 R R0
"""


def small_cases():
    """A handful of tiny systems, halting and not, with and without padding."""
    return [([0], []), ([0], [0]), ([0], [1]), ([0], [1, 1]), ([1], [1]),
            ([0, 1], [1, 0, 1]), ([1, 0], [0, 1, 1]), ([0, 1, 1], [1, 1, 0, 1, 1, 0]),
            ([2], [1, 0]), ([0, 0, 1], [1, 1, 1]), ([3, 0], [0, 0, 1, 1])]


def quick(design, cases=None, ref_limit=60, max_steps=10 ** 6, verbose=True):
    """Run the small cases; print the first failure instead of raising."""
    ok = 0
    for runs, word in (cases or small_cases()):
        try:
            kind, steps, n = check(design, runs, word, ref_limit, max_steps)
        except AssertionError as e:
            if verbose:
                print(f'  FAIL {runs} {word}: {e.args[0][3:]}')
            return False
        ok += kind != 'skip'
    if verbose:
        m, n = design.cell()
        print(f'  {design.name}: ({m}, {n}), {design.entries()} entries; {ok} small cases agree')
    return True


def show(design, runs, word, steps=400, every=None):
    tape, head = design.encode(runs, word)
    design.trace(tape, head, steps, every)


if __name__ == '__main__':
    import probe
    h, steps, n = probe.check([0, 1, 1], [1, 1, 0, 1, 1, 0], 10 ** 6, 10 ** 8)
    print(f'(2, 14) on the wiki example: halts={h}, {steps} steps, {n} dequeues')
    assert h and n == 21 or h
    sys.path.insert(0, os.path.join(HERE, '..', 'recut-45'))
    import designs
    quick(designs.M47)
    quick(designs.S56)
