"""Print a fullcat pickle: per pair, distinct outcomes with class counts;
then the product types not in the input set.

python3 -I show.py CAT.pkl [--classes]
"""
import pickle
import sys
from collections import Counter

d = pickle.load(open(sys.argv[1], 'rb'))
types = d['types']
lib = d['lib']
full = '--classes' in sys.argv
newtypes = Counter()
for (x, y), seen in d['data'].items():
    outs = Counter()
    for c, (v1, v2, o, ok) in sorted(seen.items()):
        names = ' '.join(n for n, v in o) or '(nothing)'
        if not ok:
            names += ' [U]'
        outs[names] += 1
        for n, v in o:
            if n not in types:
                newtypes[n] += 1
    if full:
        print('%s + %s:' % (x, y))
        for c, (v1, v2, o, ok) in sorted(seen.items()):
            print('   %-10s %s%s' % (c, ' '.join('%s%s' % (n, v) for n, v in o), '' if ok else ' [U]'))
    else:
        print('%-5s + %-5s %s' % (x, y, '; '.join('%s x%d' % kv for kv in outs.most_common())))
print()
for n, k in newtypes.most_common():
    fam, w, core, p, dd = lib[n] if n in lib else ('?', '?', '?', '?', '?')
    print('new %-14s x%-3d fam %-5s w%-3s period (%s,%s) core %s' % (n, k, fam, w, p, dd, core))
