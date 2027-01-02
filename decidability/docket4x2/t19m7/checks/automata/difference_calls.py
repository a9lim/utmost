"""Conjugate the original call pairs, preserving the original edge relation."""

from calls import valid
from difference import d, und
import sys

for line in sys.stdin:
    w, x = line.split()
    assert valid(w, x) and w.startswith("1") and x.startswith("1")
    a, b = d(w), d(x)
    assert und(a) == w and und(b) == x
    print(a, b)
