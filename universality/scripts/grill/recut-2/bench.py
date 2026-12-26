"""Bench for the two-state recut (notes: ../../../grill/recut-2-states.md).

Reuses ../recut-45/harness.py (Design, Grill Tag reference, prefix-XOR
register), ../../lab214/probe.py (the (2, 14) as printed) and
../recut-3/g38.py (mu, the skip-tag `expected` trace).

    python3 bench.py            # self-check: (2, 14) wiki example, G38 cases
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
for d in (os.path.join(HERE, '..', 'recut-45'), os.path.join(HERE, '..', '..', 'lab214'),
          os.path.join(HERE, '..', 'recut-3')):
    if d not in sys.path:
        sys.path.append(d)

from harness import (Design, grill_steps, register, xor_encode, xor_outputs,   # noqa: E402,F401
                     pow2_at_least)

# The two-state register of the (2, 14): states named 0 and 1 as in the answer.
REG2 = """
0 e -> e R 1
0 P -> p L 0
1 P -> p R 1
0 p -> P L 0
1 p -> q R 0
0 q -> P R 1
"""

# The word half of the (2, 14) as printed.
WORD214 = """
0 > -> < R 0
1 > -> < R 1
0 < -> > L 0
1 < -> < L 0
0 i -> a R 0
1 i -> < L 1
0 I -> A R 0
1 I -> < R 0
0 a -> x L 0
1 a -> i L 1
0 A -> X L 0
1 A -> I L 1
0 X -> a R 0
1 X -> a R 1
0 x -> A R 0
1 x -> A R 1
0 _ -> o L 0
1 _ -> halt
0 o -> _ L 1
1 o -> A R 0
"""

SYM214 = ['_', 'o', '<', '>', 'i', 'I', 'a', 'A', 'x', 'X', 'e', 'p', 'P', 'q']


def reg2_cells(cmds):
    """Register cells (as p/P) of the two-state register for the command
    string `cmds` (1 = leaves in state 1). The register stores a command
    inverted: a 1 in the last cell leaves in state 0."""
    reg = register([1 - c for c in cmds])
    return ['e'] + ['P' if c else 'p' for c in reg]


def pad_to_pow2(runs, cost):
    """Lengthen the last run so that sum(cost(n)) is a power of two, if
    cost is n + const; return None if it cannot be done by one run."""
    base = sum(cost(n) for n in runs)
    size = pow2_at_least(base)
    return list(runs[:-1]) + [runs[-1] + (size - base)]


def show(design, runs, word, steps=400, every=None):
    tape, head = design.encode(runs, word)
    design.trace(tape, head, steps, every)


def run_words(design, runs, word, max_steps=3 * 10 ** 6, max_words=400):
    enc = design.encode(runs, word)
    if enc is None:
        return None
    return design.run(enc[0], enc[1], max_steps, max_words)


def load_g38():
    """recut-3/g38.py does `from bench import ...` meaning recut-3/bench.py;
    load that file under the name `bench` for the import, then restore."""
    import importlib.util
    if 'g38' in sys.modules:
        return sys.modules['g38']
    saved = sys.modules.get('bench')
    d3 = os.path.join(HERE, '..', 'recut-3')
    spec = importlib.util.spec_from_file_location('bench', os.path.join(d3, 'bench.py'))
    b3 = importlib.util.module_from_spec(spec)
    sys.modules['bench'] = b3
    spec.loader.exec_module(b3)
    spec = importlib.util.spec_from_file_location('g38', os.path.join(d3, 'g38.py'))
    g = importlib.util.module_from_spec(spec)
    sys.modules['g38'] = g
    spec.loader.exec_module(g)
    if saved is not None:
        sys.modules['bench'] = saved
    else:
        del sys.modules['bench']
    return g


def M214_design():
    import probe

    def encode(runs, word):
        cmds = probe.commands(runs)
        tape = reg2_cells(cmds) + ['>'] + ['iI'[b] for b in word]
        return tape, len(tape) - len(word) - 1

    def read(tape, head):
        rest = ''.join(tape[head:]).rstrip('_')
        body = rest.lstrip('><')
        if set(rest[:len(rest) - len(body)]) <= {'>'} and set(body) <= {'i', 'I'}:
            return tuple(1 if c == 'I' else 0 for c in body)
        return None
    # start state is the answer's state 1
    return Design('M214', ['1', '0'], SYM214, REG2 + WORD214, '1', encode, set(), read)


if __name__ == '__main__':
    import probe
    h, steps, n = probe.check([0, 1, 1], [1, 1, 0, 1, 1, 0], 10 ** 6, 10 ** 8)
    print(f'(2, 14) as printed, wiki example: halts={h}, {steps} steps, {n} dequeues')
    assert h and steps == 7959
    M = M214_design()
    tape, head = M.encode([0, 1, 1], [1, 1, 0, 1, 1, 0])
    status, steps, _ = M.run(tape, head, 10 ** 6, 10 ** 6)
    print(f'(2, 14) as a Design: {status}, {steps} steps, {M.entries()} entries; spec {M.spec()}')
    assert status == 'halt' and steps == 7959
    g38 = load_g38()
    for runs, word in [([0], []), ([1], [1]), ([0, 2], [1, 0, 1]), ([0, 1, 1, 2], [1, 1, 0, 1, 1, 0]),
                       ([7], [0, 1])]:
        print('G38', runs, word, g38.check(runs, word, 80, 10 ** 6))
