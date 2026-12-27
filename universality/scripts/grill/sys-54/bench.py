"""Bench for the (5, 4) system lane (notes: ../../../grill/system-5x4.md).

Built on ../recut-45/harness.py (Design, Grill Tag reference, the register
encoder) and ../recut-few/ (INV, the (8, 3) machine, with its `want` trace).

    python3 bench.py            # self-check: INV reproduces on its small cases

Here a design is a pair (system, table). The system is given as a Python
generator of reference configurations; the table as a `Design`. `compare`
runs both and checks the observed words agree at every watch point.
"""
import os
import sys
import importlib.util

HERE = os.path.dirname(os.path.abspath(__file__))
FEW = os.path.join(HERE, '..', 'recut-few')
for d in ('recut-45', 'recut-3', 'recut-few'):
    sys.path.insert(0, os.path.join(HERE, '..', d))

_mine = sys.modules.get('bench')
_spec = importlib.util.spec_from_file_location('fewbench', os.path.join(FEW, 'bench.py'))
_few = importlib.util.module_from_spec(_spec)
sys.modules['bench'] = sys.modules['fewbench'] = _few
_spec.loader.exec_module(_few)
import inv as _inv                                                           # noqa: E402
from inv import INV, want, commands                                          # noqa: E402,F401
from d3 import encodable, spaced                                             # noqa: E402,F401
if _mine is not None:
    sys.modules['bench'] = _mine
else:
    del sys.modules['bench']

from harness import Design, grill_steps, register, xor_encode, xor_outputs, pow2_at_least  # noqa: E402,F401

SMALL = _inv.SMALL


def spec(design):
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


def compare(design, ref, halts, tape, head, limit=120, max_steps=3 * 10 ** 6, ctx=()):
    """ref: list of expected observations (in order); halts: whether the
    reference halts within the limit. Returns ('halt'|'run', steps, n) or
    raises AssertionError with a message."""
    status, steps, words = design.run(tape, head, max_steps, limit + 2)
    if halts:
        assert status == 'halt', ctx + ('reference halts, machine: ' + status, steps, words[:6], ref[:6])
        assert words == ref, ctx + ('trace differs', words[:8], ref[:8])
        return 'halt', steps, len(ref)
    assert status in ('steps', 'words'), ctx + ('reference runs on, machine: ' + status, words[:6], ref[:6])
    n = min(len(words), len(ref))
    assert n > 0 and words[:n] == ref[:n], ctx + ('trace differs', words[:8], ref[:8])
    return 'run', steps, n


def show(design, tape, head, steps=400, every=None):
    design.trace(tape, head, steps, every)


def used_entries(design, tape, head, max_steps):
    """Entries reached on one run (for 'every entry is used')."""
    tape = list(tape)
    state = design.start
    seen = set()
    for _ in range(max_steps):
        if head == len(tape):
            tape.append('_')
        if head < 0:
            break
        key = (state, tape[head])
        seen.add(key)
        d = design.delta.get(key)
        if d is None:
            break
        tape[head] = d[0]
        head += d[1]
        state = d[2]
    return seen


if __name__ == '__main__':
    assert spec(INV) == '0RC1LA2LB_0RD2LB1LA_0RE1RC2RC_1RF1RD2RD_---1RD2LH_2LH0RG0RH_2LH1RG2RG_0LA1LH2LH'
    ok = 0
    for runs, word in SMALL:
        r = _inv.check(INV, runs, word, 80, 10 ** 6)
        ok += r[0] != 'skip'
    print('INV (8, 3):', INV.entries(), 'entries;', ok, 'small cases agree with Grill Tag')
