"""Numbers for the `decide` examples of lean/Universality/M2N14.lean.

Uses the table, encoder and Grill Tag reference of ../../lab214/probe.py
(the encoder the Lean `encodeTape` mirrors) and prints, for a few small
systems: the tape in the repository's symbol numbering, the number of
dequeues of the reference, and the exact number of machine steps to the
halt, the halting step included.

    python3 examples.py
"""
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'lab214'))
import probe  # noqa: E402

CASES = [
    ([0, 1, 1], [1, 1, 0, 1, 1, 0]),   # the wiki's example
    ([0], []),                         # empty start word
    ([0], [1]),                        # the word is empty while it is extended
    ([0], [1, 1]),                     # one run, the grill 0
    ([2], [0, 1, 0]),                  # one run, does not halt
    ([1, 0], [1, 0, 0, 0]),
]

LIMIT = 200                            # dequeues of the reference

for runs, word in CASES:
    tape, head = probe.encode(runs, word)
    nums = [probe.ORDER.index(c) for c in tape]
    ref = []                           # bounded: a system need not halt
    for w in probe.grill_steps(runs, word):
        ref.append(w)
        if len(ref) >= LIMIT:
            break
    ref_halts = len(ref) < LIMIT
    halted, steps, words = probe.run(list(tape), head, '1', 10 ** 5)
    print(f'runs={runs} word={word}', flush=True)
    print(f'  left  = {nums[:head]}')
    print(f'  right = {nums[head:]}')
    print(f'  reference: halts={ref_halts} dequeues={len(ref) if ref_halts else None}')
    print(f'  machine:   halted={halted} steps={steps} idle moments={len(words)}', flush=True)
