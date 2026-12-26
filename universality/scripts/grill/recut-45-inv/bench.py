"""Bench for the INV carry-over to (4, 5) / (5, 4) (notes: ../../../grill/recut-4-5-inv.md).

Built on ../recut-few/ (bench.py, inv.py: the (8, 3) machine INV, its `want`
trace and `check`) and ../recut-45/harness.py (Design, Grill Tag, register).

    python3 bench.py            # self-check: INV on its small cases

A design here is a `Design` with
    encode(runs, word) -> (tape, head) | None
    watch: the entries at which the machine "moves on" to the next cell
    read(tape, head) -> the Grill Tag bits from the current cell to the end
and is compared with `inv.want`: at each move the cells from the current
cell on are Q ++ [0] (c a 0) or Q ++ [0] ++ (1 0)^n (c a 1), at every Grill
Tag step in order; halting agrees.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
FEW = os.path.join(HERE, '..', 'recut-few')
for d in ('recut-45', 'recut-3', 'recut-few'):
    sys.path.insert(0, os.path.join(HERE, '..', d))

# ../recut-few/inv.py and d3.py do `from bench import ...` and mean the bench
# of their own directory; load that one under the name `bench` while they are
# imported, then give the name back to this file.
import importlib.util                                                        # noqa: E402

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

from harness import Design, grill_steps, register, xor_encode, xor_outputs   # noqa: E402,F401

SMALL = _inv.SMALL
TINY = [([0], []), ([0], [0]), ([0], [1, 0]), ([1], [1, 0]), ([3], [1, 0]),
        ([1, 1], [0, 1, 0, 1, 0]), ([0, 2], [1, 0, 0, 1, 0])]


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


def check(design, runs, word, limit=120, max_steps=3 * 10 ** 6, want_fn=want):
    enc = design.encode(runs, word)
    if enc is None:
        return 'skip', 0, 0
    ref, halts = want_fn(runs, word, limit)
    status, steps, words = design.run(enc[0], enc[1], max_steps, limit + 2)
    ctx = (design.name, runs, word)
    if halts:
        assert status == 'halt', ctx + ('reference halts, machine: ' + status, steps)
        assert words == ref, ctx + ('trace differs', words[:5], ref[:5])
        return 'halt', steps, len(ref)
    assert status in ('steps', 'words'), ctx + ('reference runs on, machine: ' + status,)
    n = min(len(words), len(ref))
    assert n > 0 and words[:n] == ref[:n], ctx + ('trace differs', words[:5], ref[:5])
    return 'run', steps, n


def quick(design, cases=None, limit=80, max_steps=10 ** 6, verbose=True, want_fn=want):
    ok = 0
    for runs, word in (cases or SMALL):
        try:
            kind, steps, n = check(design, runs, word, limit, max_steps, want_fn)
        except AssertionError as e:
            if verbose:
                print(f'  FAIL {design.name} {runs} {word}: {e.args[0][3:]}')
            return False
        ok += kind != 'skip'
    if verbose:
        m, n = design.cell()
        print(f'  {design.name}: ({m}, {n}), {design.entries()} entries of {m*n}; {ok} small cases agree;'
              f' unused {design.unused()}')
        print('   spec:', spec(design))
    return True


def show(design, runs, word, steps=400, every=None):
    tape, head = design.encode(runs, word)
    design.trace(tape, head, steps, every)


if __name__ == '__main__':
    assert spec(INV) == '0RC1LA2LB_0RD2LB1LA_0RE1RC2RC_1RF1RD2RD_---1RD2LH_2LH0RG0RH_2LH1RG2RG_0LA1LH2LH'
    assert quick(INV)
