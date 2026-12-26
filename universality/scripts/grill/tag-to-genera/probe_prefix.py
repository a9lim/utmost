#!/usr/bin/env python3
"""Does Grill Tag need the second undefined behaviour of the esolangs page
on Genera Tag ("running a generation from the prefix that precedes the halt
symbol, the next generation would also contain a halt symbol"), which
`Genera.Normal` in lean/Utmost/GeneraTag.lean does not ask for?

Uses the compiler and the check of ../../lab214/genera.py unchanged. Three
symbols, P = 0, Q = 1, $ = 2, start word `P`, and P yields `Q $` at position
0, so generation 1 is `Q $`: one halt symbol, as `Normal.single` wants. The
two systems differ only in what Q yields at the position it is read at:

  control   Q -> Q Q      the prefix `Q` yields no halt symbol
  second    Q -> $ Q      the prefix `Q` yields a halt symbol

    python3 probe_prefix.py
"""
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "lab214"))
from genera import Genera, check  # noqa: E402

P, Q, HALT = 0, 1, 2


def system(q_yield, width_p):
    width = [width_p, 0, 0]
    prod = [
        [(Q, HALT), (Q, HALT)],  # P
        [q_yield, q_yield],      # Q, the same at both positions
        [(Q, Q), (Q, Q)],        # $, irrelevant
    ]
    return Genera(width, prod, HALT)


for width_p in (0, 1):
    for name, q_yield in (("control Q -> Q Q", (Q, Q)), ("second  Q -> $ Q", (HALT, Q)),
                          ("second  Q -> Q $", (Q, HALT))):
        g = system(q_yield, width_p)
        gen1, pos = g.generation([P], 0)
        assert gen1 == [Q, HALT] and gen1.count(HALT) == 1
        try:
            r = check(g, [P], 5, 3_000_000)
            print("width(P)=%d  %s: %s" % (width_p, name, r))
        except AssertionError as e:
            print("width(P)=%d  %s: FAILS, %s" % (width_p, name, e))
