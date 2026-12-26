"""Probe for section 8 of the notes: in a Grill Tag program compiled from
Genera Tag (../../lab214/genera.py), which runs are ever read on a 1?

A run that is never read on a 1 can be lengthened freely, which is the one
way a machine without padding (M46, RV46) could still take such programs:
the command string has even length, and a dead run adds 2 per unit.

    python3 dead_run_probe.py
"""
import os
import random
import sys
from collections import deque

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', 'lab214'))
from genera import Genera, grill  # noqa: E402


def probe(width, prod, halt, word, steps):
    g = Genera(width, prod, halt)
    runs = g.runs()
    queue = deque(b for y in word for b in g.enc_e(y))
    hit = [0] * len(runs)
    ptr = 0
    for _ in range(steps):
        if not queue:
            break
        if queue.popleft():
            hit[ptr % len(runs)] += 1
            queue.extend(grill(runs[ptr % len(runs)]))
        ptr += 1
    return runs, hit, ptr


if __name__ == '__main__':
    rng = random.Random(8)
    never_all = None
    for trial in range(6):
        k = 3
        width = [rng.randint(0, 1) for _ in range(k)]
        prod = [[(rng.randrange(k), rng.randrange(k)), (rng.randrange(k), rng.randrange(k))]
                for _ in range(k)]
        halt = rng.randrange(k)
        word = [rng.randrange(k) for _ in range(rng.randint(1, 3))]
        runs, hit, ptr = probe(width, prod, halt, word, 400000)
        never = {i for i, h in enumerate(hit) if h == 0}
        never_all = never if never_all is None else never_all & never
        odd_never = sum(1 for i in never if i % 2)
        print(f'system {trial}: {len(runs)} runs, command length {sum(2 * n + 2 for n in runs)}, '
              f'{ptr} dequeues, runs never read on a 1: {len(never)} '
              f'({odd_never} at odd index, {len(never) - odd_never} at even index)')
    print('never read on a 1 in any of the six (same alphabet size, so same program length):',
          len(never_all), 'runs, e.g.', sorted(never_all)[:12])
