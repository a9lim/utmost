"""Every small system on INV: all programs of weight 1, 2, 4 and 8 (every
list of runs with that weight) on all words of up to 5 cells, spaced or not.

    python3 small_all.py       # under a minute

Uses the interpreter and the expected trace of test.py.
"""
import itertools
import time

from test import check


def programs(weight):
    """All lists of runs with sum (n + 1) = weight."""
    if weight == 0:
        yield []
        return
    for first in range(weight):
        for rest in programs(weight - first - 1):
            yield [first] + rest


if __name__ == '__main__':
    t0 = time.time()
    total = nh = moves = 0
    for weight in (1, 2, 4, 8):
        for runs in programs(weight):
            for n in range(6):
                for word in itertools.product((0, 1), repeat=n):
                    h, d, _ = check(runs, list(word), 40, 2 * 10 ** 6)
                    total += 1
                    nh += h
                    moves += d
    print(f'{total} systems (weights 1, 2, 4, 8; words of 0 to 5 cells): all agree; '
          f'{nh} halt, {total - nh} run on for 40 Grill Tag steps; {moves} moves compared; '
          f'{time.time() - t0:.0f} s')
