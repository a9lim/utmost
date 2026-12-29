"""Glider words at other time phases, for the left lane's chain tool.

A word g from left/r110.GLIDERS sits in ES-phase ether.  Evolving the block
k steps and cutting it again between two ES-phase windows gives a word for
the same glider translated by (k, -4k) relative to the ether, i.e. moved by
k classes (phi(1, -4) = 14) against any A train.  phased(name, k) returns
that word.
"""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'left'))
from r110 import ES, GLIDERS, from_str, to_str, step


def phased(name, k, margin=8):
    g = GLIDERS.get(name, name)
    s = ES * margin + g + ES * margin
    W = len(s); x = from_str(s); mask = (1 << W) - 1
    for _ in range(k):
        x = step(x, mask)
    r = to_str(x, W)
    lo, hi = 2 * k + 14, W - 2 * k - 28       # stay clear of the edges
    starts = [i for i in range(lo, hi) if r[i:i + 14] == ES]
    mid = len(ES) * margin
    a = max(i for i in starts if i < mid - 20)
    b = min(i for i in starts if i > mid + len(g) + 20)
    return r[a:b]


if __name__ == '__main__':
    for k in range(int(sys.argv[2]) if len(sys.argv) > 2 else 6):
        print(k, phased(sys.argv[1], k))
