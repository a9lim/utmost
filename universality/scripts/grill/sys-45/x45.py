"""X45: the reversed layout (D45) with a consumed 1 left as a `1` in the
garbage, where the leftward sweep reads it as a carry into the register.
Notes: ../../../grill/system-4x5.md section 7.

    python3 x45.py

The garbage is then part of the prefix-XOR chain, so the commands depend on
what was read. The queue is still only a counter (section 2).
"""
import importlib.util
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
_spec = importlib.util.spec_from_file_location('bench', os.path.join(HERE, '..', 'recut-45-inv', 'bench.py'))
_b = importlib.util.module_from_spec(_spec)
sys.modules['bench'] = _b
_spec.loader.exec_module(_b)
sys.path.insert(0, os.path.join(HERE, '..', 'recut-45-inv'))
import p55  # noqa: E402
from bench import Design, spec  # noqa: E402

X45_RULES = p55.REG4 + """
L0 a -> a L L0
L0 b -> b L L0
R0 a -> a L L0      # command 0 on a 0: nothing
R0 b -> b R L1      # command 0 on a 1: cross as L1, append `0 1`
R1 a -> 0 L L0      # command 1 on a 0: move on, garbage 0
R1 b -> 1 L L0      # command 1 on a 1: move on, garbage 1  (D45 writes 0 here)
L1 a -> a R L1
L1 b -> b R L1
R1 _ -> b L R0
R0 _ -> a L L0
"""


def read(tape, head):
    q = p55.read_from(tape, head)
    chain = tuple(int(c) for c in tape[1:head])
    return q, chain


X45 = Design('X45', ['L0', 'L1', 'R0', 'R1'], ['_', '0', '1', 'a', 'b'], X45_RULES,
             'L0', p55.encode, {('R1', 'a'), ('R1', 'b')}, read)


def x_ref(runs, word, limit, stream=None):
    """(queue, chain) at each consumption. The chain is register + garbage,
    left to right; a sweep from the right end replaces each cell by the XOR
    of itself and everything to its right, and the command is the leftmost
    new cell. A cell written at a move joins the sweeps one sweep later."""
    tape, head = p55.encode(runs, word)
    chain = [int(c) for c in tape[1:head + 2]]
    skip = True      # the sweep after a move starts left of the cell just written
    q = list(word)
    out = []
    while len(out) < limit:
        carry = 0
        last = len(chain) - (2 if skip else 1)
        skip = False
        for i in range(last, -1, -1):
            chain[i] ^= carry
            carry = chain[i]
        cmd = carry
        if stream is not None:
            stream.append(cmd)
        if not q:
            q += [0] if cmd == 0 else [1, 0, 1]
            continue
        if cmd == 0:
            if q[0]:
                q += [0, 1]
        else:
            out.append((tuple(q), tuple(chain)))
            chain.append(q.pop(0))
            skip = True
    return out


if __name__ == '__main__':
    print('spec', spec(X45), 'entries', X45.entries())
    rng = random.Random(7)
    ok = 0
    for trial in range(200):
        weight = rng.choice([4, 8, 16])
        runs, left = [], weight
        while left > 0:
            n = min(left - 1, rng.choice([0, 0, 1, 1, 2, 3]))
            runs.append(n)
            left -= n + 1
        rng.shuffle(runs)
        word = [rng.randint(0, 1) for _ in range(rng.randint(1, 6))]
        want = x_ref(runs, word, 40)
        tape, head = p55.encode(runs, word)
        status, steps, words = X45.run(tape, head, 4 * 10 ** 5, 39)
        n = min(len(words), len(want))
        assert n > 0 and words[:n] == want[:n], (runs, word, words[:3], want[:3])
        ok += 1
    print('X45 agrees with the chain reference on', ok, 'random systems')
    for runs, word in [([1, 1], [1, 0, 1]), ([3], [1, 1, 0]), ([0, 2, 1, 1], [1, 0, 0, 1])]:
        s = []
        got = x_ref(runs, word, 400, s)
        q, chain = got[-1]
        print(runs, word, 'commands:', ''.join(map(str, s[:96])))
        print('    after', len(got), 'moves: queue length', len(q), ' chain length', len(chain),
              ' ones among', len(s), 'commands:', sum(s))
