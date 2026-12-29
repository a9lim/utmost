"""Tight composites behind Cook's gun: gliders whose cores are 0-60 cells
apart (the wall lane's compose keeps 56 cells of ether margin between
cores, so the program lane's 'gap 14' pairs started 70 cells apart and
bound states were never placed).  Random payloads of two or three gliders,
the first 150-400 cells behind the gun's core, the rest `gap` ether cells
after the previous core; gun-frame period after settling, as near.py.

python3 -I tight.py seed N [g0 g1] [settle] [K] [span]
"""
import os
import random
import sys
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'program'))
sys.path.insert(0, os.path.join(HERE, '..', 'wall'))
import gunarr                                    # noqa: E402
from lib import glider_word, WORDS, SPEC         # noqa: E402
from gliders import ether_word, phase_of         # noqa: E402

NAMES = ['Ebar', 'E1', 'E2', 'E3', 'F', 'C1', 'C2', 'C3', 'D1', 'D2', 'G1']


def build(items, T):
    """items: [(name, j, gap)] after the gun: core of `name` evolved j steps,
    `gap` (or a few more, for the ether phase) ether cells after the
    previous core.  Returns (row, index of the gun's core start)."""
    lead = T + 400
    gw = WORDS['gun']
    pl = phase_of(gw[:14])
    row = ether_word((pl - lead) % 14, lead) + gw[:-28]
    g0 = lead + 28
    r = phase_of(gw[-28:-14])
    for name, j, gap in items:
        g = glider_word(name, j)
        pc = phase_of(g[14:28])            # rotation of g[14]
        pc = (pc + 14) % 14                # rotation at g[28] (same mod 14)
        f = gap
        while (r + f) % 14 != pc:
            f += 1
        row += ether_word(r, f) + g[28:-28]
        r = phase_of(g[-28:-14])
    tail = int(0.7 * T) + 600
    f = tail
    while (r + f) % 14 != 3:
        f += 1
    row += ether_word(r, f + 1)
    assert row[-1] == '1'
    return row, g0


def period(items, settle=15400, K=60, span=900):
    T = settle + 77 * K
    row, g0 = build(items, T)
    W = len(row)
    x = int(row, 2)
    wins = []
    for t in range(T + 1):
        if t >= settle and (t - settle) % 77 == 0:
            Wt = max(W, x.bit_length())
            off = Wt - W
            s = format(x, '0%db' % Wt)
            lo = g0 - 20 * (t // 77) - 40 + off
            wins.append(s[lo:lo + span])
        x = gunarr.step(x)
    for p in range(1, K // 2):
        if all(wins[i] == wins[i + p] for i in range(K + 1 - p)):
            return p
    return None


if __name__ == '__main__':
    seed, N = int(sys.argv[1]), int(sys.argv[2])
    g0_, g1_ = (int(sys.argv[3]), int(sys.argv[4])) if len(sys.argv) > 4 else (0, 60)
    settle = int(sys.argv[5]) if len(sys.argv) > 5 else 15400
    K = int(sys.argv[6]) if len(sys.argv) > 6 else 60
    span = int(sys.argv[7]) if len(sys.argv) > 7 else 900
    rng = random.Random(seed)
    hist = Counter()
    for n in range(N):
        k = rng.choice([2, 2, 3])
        items = [(rng.choice(NAMES), 0, rng.randrange(150, 400))]
        items[0] = (items[0][0], rng.randrange(SPEC[items[0][0]][0]), items[0][2])
        for _ in range(k - 1):
            nm = rng.choice(NAMES)
            items.append((nm, rng.randrange(SPEC[nm][0]), rng.randrange(g0_, g1_ + 1)))
        p = period(items, settle, K, span)
        hist[p] += 1
        if p not in (1, 2):
            print('items', items, 'period', p, flush=True)
    print('hist', dict(hist), flush=True)
