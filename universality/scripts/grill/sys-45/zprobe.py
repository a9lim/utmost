"""A probe of System Z with condition H on random small programs: what are
the ends, and how long do halting runs last? (Notes: section 6.)

    python3 zprobe.py [count] [seed]

A probe, not a survey: a few thousand random systems, each cut off at
`CAP` removals or a queue of `BIG` cells.
"""
import random
import sys
from collections import Counter, deque

CAP = 200_000
BIG = 20_000


def run(runs, word):
    """('halt'|'empty'|'cycle'|'big'|'cap', removals, peak queue length)."""
    k = len(runs)
    q = deque(word)
    p = 0
    seen = {}
    peak = len(q)
    for t in range(CAP):
        if not q:
            return 'empty', t, peak
        if len(q) <= 24:
            key = (tuple(q), p)
            if key in seen:
                return 'cycle', t, peak
            seen[key] = t
        x = q.popleft()
        if x == 0:
            q.extend([0] * runs[p])
            p = (p + 1) % k
        else:
            if not q and runs[p] >= 1:
                return 'halt', t + 1, peak
            q.extend([1] * runs[p])
            q.extend([0] * runs[(p + 1) % k])
            p = (p + 2) % k
        if len(q) > peak:
            peak = len(q)
            if peak > BIG:
                return 'big', t, peak
    return 'cap', CAP, peak


if __name__ == '__main__':
    count = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
    rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 4)
    ends = Counter()
    best = []
    caps = []
    for _ in range(count):
        k = rng.randint(2, 9)
        runs = [rng.choice([0, 0, 0, 1, 1, 2, 3]) for _ in range(k)]
        word = [rng.randint(0, 1) for _ in range(rng.randint(1, 8))]
        end, t, peak = run(runs, word)
        ends[end] += 1
        if end == 'halt':
            best.append((t, peak, runs, word))
        if end == 'cap':
            caps.append((peak, runs, word))
    print(dict(ends))
    best.sort(reverse=True)
    print('longest halting runs (removals, peak queue, runs, word):')
    for b in best[:12]:
        print('   ', b)
    print('still running at the cap, bounded so far (peak, runs, word):')
    for c in sorted(caps)[:8]:
        print('   ', c)
