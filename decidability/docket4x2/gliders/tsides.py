#!/usr/bin/env python3
"""tsides.py OUT KL EL GL KR ER GR: write a UTMOST_RANK_SIDES file of token side automata
(the movers2 lane's `../tokens.py` in main: the last K tokens of each half-tape, the
nearest E by class 1, 2, odd >= 3, even >= 4 for runs and 1, 2, >= 3 for gaps, older by
parity / 1 or >= 2, gaps G or more out forgotten, '-' never)."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from tokens import automaton  # ../tokens.py, the movers2 lane's (in main from a521070)
out = sys.argv[1]
p = [None if x == '-' else int(x) for x in sys.argv[2:8]]
dl = automaton(p[0], p[1], p[2]); dr = automaton(p[3], p[4], p[5])
open(out, 'w').write('%d\t%d\t%s\t%s\n' % (len(dl) // 2, len(dr) // 2, ','.join(map(str, dl)), ','.join(map(str, dr))))
print(len(dl) // 2, len(dr) // 2)
