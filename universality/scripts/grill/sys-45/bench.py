"""Bench for the lane "change the system, not the machine" at (4, 5)
(notes: ../../../grill/system-4x5.md).

Built on ../recut-45/harness.py (Design, Grill Tag reference, register).

    python3 bench.py            # self-check: D45 and P55 reproduce

A design here is a harness `Design`; a *system* is a Python generator that
yields the queue (tuple of bits) at each of its steps. `agree(design, system,
runs, word)` runs both and compares the machine's queue at each watched entry
with the system's.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'recut-45'))

from harness import Design, grill_steps, register, xor_encode, xor_outputs, pow2_at_least  # noqa: E402,F401

# reversed register: sweep leftward (away from the queue), command comes back in the state
REG4 = """
L0 0 -> 0 L L0
L0 1 -> 1 L L1
L1 0 -> 1 L L1
L1 1 -> 0 L L0
L0 _ -> _ R R0
L1 _ -> _ R R1
R0 0 -> 0 R R0
R0 1 -> 1 R R0
R1 0 -> 0 R R1
R1 1 -> 1 R R1
"""

# standard register: sweep toward the queue, three states
REG3 = """
L 0 -> 0 L L
L 1 -> 1 L L
L _ -> _ R R0
R0 0 -> 0 R R0
R0 1 -> 1 R R1
R1 0 -> 1 R R1
R1 1 -> 0 R R0
"""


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


def instructions(design):
    return sum(1 for v in design.delta.values() if v is not None)


def commands01(runs):
    """Run n as the commands 0^n 1 (INV, P55, D45)."""
    s = []
    for n in runs:
        s += [0] * n + [1]
    return s


def weight_pow2(runs):
    n = sum(r + 1 for r in runs)
    return n & (n - 1) == 0


def agree(design, ref, runs, word, limit=120, max_steps=3 * 10 ** 6):
    """ref(runs, word, limit) -> (list of queues at the watched moments, halts).
    Returns ('halt'|'run'|'skip', steps, compared); raises AssertionError on
    a difference."""
    enc = design.encode(runs, word)
    if enc is None:
        return 'skip', 0, 0
    want, halts = ref(runs, word, limit)
    status, steps, words = design.run(enc[0], enc[1], max_steps, limit + 2)
    ctx = (design.name, runs, word)
    if halts:
        assert status == 'halt', ctx + ('reference halts, machine: ' + status, steps, words[:6], want[:6])
        assert words == want, ctx + ('trace differs', words[:6], want[:6])
        return 'halt', steps, len(want)
    assert status in ('steps', 'words'), ctx + ('reference runs on, machine: ' + status, steps)
    n = min(len(words), len(want))
    assert n > 0 and words[:n] == want[:n], ctx + ('trace differs', words[:6], want[:6])
    return 'run', steps, n


def show(design, runs, word, steps=400, every=None):
    tape, head = design.encode(runs, word)
    design.trace(tape, head, steps, every)


if __name__ == '__main__':
    sys.path.insert(0, os.path.join(HERE, '..', 'recut-45-inv'))
    import importlib.util
    # d45.py and p55.py do `from bench import ...` meaning recut-45-inv/bench.py
    _spec = importlib.util.spec_from_file_location('bench', os.path.join(HERE, '..', 'recut-45-inv', 'bench.py'))
    _b = importlib.util.module_from_spec(_spec)
    sys.modules['bench'] = _b
    _spec.loader.exec_module(_b)
    import d45
    import p55
    assert spec(d45.D45) == '0RC1LA2LB3LA4LA_0RD2LB1LA3RB4RB_3LA1RC2RC3LA4RB_4LC1RD2RD1LA1LA'
    assert spec(p55.P55) == '0RC1LA2LB3LA4LA_0RD2LB1LA3RB4RB_0LA1RC2RC3LA4RB_4LE1RD2RD1LA1RE_3LA------3RE4RE'
    n = 0
    for runs, word in [([1], [1, 0]), ([3], [1, 0]), ([1, 1], [0, 1, 0, 1, 0]), ([0, 2], [1, 0, 0, 1, 0]),
                       ([7], [0, 1, 0]), ([1, 0, 1, 0, 0, 0], [1, 1])]:
        ref, emptied = d45.pairs_only(runs, word, 60)
        tape, head = p55.encode(runs, word)
        status, steps, words = d45.D45.run(tape, head, 10 ** 6, len(ref) - 1)
        k = min(len(words), len(ref))
        assert k > 0 and words[:k] == ref[:k]
        n += 1
    print('D45 reproduces on', n, 'cases against the pairs-only system')
    ok = 0
    for runs, word in p55.CASES:
        kind, steps, k = agree(p55.P55, p55.want, runs, word, 80, 10 ** 6)
        ok += kind != 'skip'
    print('P55 reproduces on', ok, 'cases against Grill Tag')
