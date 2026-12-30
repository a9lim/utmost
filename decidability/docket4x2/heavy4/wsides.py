#!/usr/bin/env python3
"""wsides.py KL KR [OUT]: side automata for a wall machine (symbols 0, 1 and the wall 2), written
for UTMOST_RANK_SIDES (heavy4 lane). The left automaton remembers the KL cells nearest the head
(symbol 2 is a sink); the right one the KR nearest cells and whether a wall has been read (it
reads from the far end, so the wall comes before the region)."""
import sys, itertools
kl, kr = int(sys.argv[1]), int(sys.argv[2])
out = sys.argv[3] if len(sys.argv) > 3 else None
def window(k, flag):
    states = [()]  # start: no cells seen (equivalent to blanks)
    idx = {(): 0}
    d = {}
    todo = [()]
    while todo:
        s = todo.pop(0)
        for x in range(3):
            if s == 'SINK':
                t = 'SINK'
            elif flag:
                w, seen = s if s else ((0,) * k, False)
                if x == 2:
                    t = ((0,) * k, True) if not seen else 'SINK'
                else:
                    t = ((w + (x,))[-k:] if k else (), seen)
                if t == ((0,) * k, False): t = ()
            else:
                w = s if s else (0,) * k
                if x == 2: t = 'SINK'
                else:
                    t = (w + (x,))[-k:] if k else ()
                    if t == (0,) * k: t = ()
            if t not in idx:
                idx[t] = len(states); states.append(t); todo.append(t)
            d[idx[s] if s != 'SINK' else idx['SINK'], x] = idx[t]
    K = len(states)
    return K, [d[a, x] for a in range(K) for x in range(3)]
KL, dl = window(kl, False)
KR, dr = window(kr, True)
line = '%d\t%d\t%s\t%s' % (KL, KR, ','.join(map(str, dl)), ','.join(map(str, dr)))
if out: open(out, 'w').write(line + '\n')
else: print(line)
