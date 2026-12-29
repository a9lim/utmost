"""Rows of safe packets in the true V37b dynamics (reversible.md section 6).

Safe packets (v37b_coset.check with alignment, cyclic spill) whose group count
is 0 mod step (so every packet of a row starts at a phase of the coset) are concatenated
at random into one cyclic queue whose total group count and start phase fit
the coset; the queue then runs with the real spill between neighbours.  If
the coset framework is right, such rows never halt.  Controls: the same rows
started at a phase outside the coset, and rows of random words.

    python3 v37b_rows.py QS E GMAX AMAX TRIALS PASSES SEED
"""
import itertools
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import v37b_coset as V  # noqa: E402
from v37b_packets import word  # noqa: E402
from v37b_wire import run  # noqa: E402


if __name__ == '__main__':
    qs = [int(c) for c in sys.argv[1].split(',')]
    E = tuple(int(c) for c in sys.argv[2].split(','))
    gmax, amax, trials, passes, seed = map(int, sys.argv[3:8])
    P = len(qs)
    step = P // len(E)
    safe = [word(g) for n in range(1, gmax + 1)
            for g in itertools.product(range(amax + 1), repeat=n)
            if sum(word(g)) % step == 0 and V.check(qs, E, word(g), 7, step)]
    rng = random.Random(seed)
    print('program', qs, 'coset', E, 'safe packets', len(safe))
    for label in ('safe rows, start in coset', 'safe rows, start outside', 'random rows, start in coset'):
        tally = {}
        for _ in range(trials):
            while True:
                if label.startswith('random'):
                    segs = [tuple(rng.choice((0, 1, 1)) for _ in range(rng.randint(1, 8))) + (1,)
                            for _ in range(rng.randint(2, 6))]
                    if not all(sum(x) % step == 0 for x in segs):
                        continue
                else:
                    segs = [rng.choice(safe) for _ in range(rng.randint(2, 8))]
                if all(sum(s) % step == 0 for s in segs):
                    break
            start = E[0] if 'outside' not in label else (E[0] + 1) % P
            # every packet's count is 0 mod step, so every packet starts in the coset
            log, end = run(qs, [(i, list(s)) for i, s in enumerate(segs)], start, passes, cap=300000)
            tally[end[0]] = tally.get(end[0], 0) + 1
        print('  ', label, tally)
