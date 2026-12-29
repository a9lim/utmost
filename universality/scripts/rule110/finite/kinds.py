"""Tally rule kinds in fullcat pickles.  python3 -I kinds.py CAT.pkl ..."""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from collections import Counter
import model

FIX = {'G~w4#74': 'G2', 'G~w0#82': 'G5', 'E~w13#80': 'E9'}
rules, lib = model.load(sys.argv[1:], FIX)
tal = Counter(model.kind(r, lib) for r in rules)
print(len(rules), 'rules', dict(tal))
pairs = Counter()
for r in rules:
    pairs[(r.x, r.y, model.kind(r, lib))] += 1
for k in ('strict',):
    print('strict rules:')
    for r in rules:
        if model.kind(r, lib) == 'strict':
            print('   ', r, '  (crossing)' if model.crossing(r) else '')
