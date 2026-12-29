"""Classify gun payloads that tight.period leaves unsettled: is the gun
alive at the end (its core window 77-periodic in the gun frame), and if
so, the gun-frame period of a wide window over a long horizon.

python3 -I classify.py out_file [settle] [K]
  reads lines 'j J g G j2 J2 g2 G2 period None' (dock.py output)
"""
import os
import re
import sys
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'supply'))
sys.path.insert(0, os.path.join(HERE, '..', 'program'))
import tight                                     # noqa: E402
import gunarr                                    # noqa: E402


def windows(items, settle, K, lo_off, span):
    T = settle + 77 * K
    row, g0 = tight.build(items, T)
    W = len(row)
    x = int(row, 2)
    wins = []
    for t in range(T + 1):
        if t >= settle and (t - settle) % 77 == 0:
            Wt = max(W, x.bit_length())
            off = Wt - W
            s = format(x, '0%db' % Wt)
            lo = g0 - 20 * (t // 77) + lo_off + off
            wins.append(s[lo:lo + span])
        x = gunarr.step(x)
    return wins


def per(wins):
    K = len(wins) - 1
    for p in range(1, K // 2):
        if all(wins[i] == wins[i + p] for i in range(K + 1 - p)):
            return p
    return None


def classify(items, settle=20000, K=120):
    core = windows(items, settle, 8, -40, 100)
    if per(core) != 1:
        return 'gun dead'
    return 'alive, period %s' % per(windows(items, settle, K, -40, 2500))


if __name__ == '__main__':
    settle = int(sys.argv[2]) if len(sys.argv) > 2 else 20000
    K = int(sys.argv[3]) if len(sys.argv) > 3 else 120
    hist = Counter()
    for line in open(sys.argv[1]):
        m = re.match(r'j (\d+) g (\d+) j2 (\d+) g2 (\d+) period None', line)
        if not m:
            continue
        j, g, j2, g2 = map(int, m.groups())
        c = classify([('Ebar', j, g), ('Ebar', j2, g2)], settle, K)
        hist[c] += 1
        if c != 'gun dead':
            print(j, g, j2, g2, c, flush=True)
    print('hist', dict(hist), flush=True)
