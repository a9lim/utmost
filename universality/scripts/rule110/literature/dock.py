"""Docked Ebars behind Cook's gun (Martinez et al.'s gun^n is the gun
'extended by Ebars'): one or two Ebars at every phase and at small gaps
behind the gun's core, gun-frame period of the window after settling
(the supply lane's tight.period).

python3 -I dock.py j0 j1 gmax [n] [settle] [K]   (Ebar phases j0..j1-1)
"""
import os
import sys
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'supply'))
import tight                                     # noqa: E402

if __name__ == '__main__':
    j0, j1, gmax = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    n = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    settle = int(sys.argv[5]) if len(sys.argv) > 5 else 6000
    K = int(sys.argv[6]) if len(sys.argv) > 6 else 40
    hist = Counter()
    for j in range(j0, j1):
        for g in range(0, gmax + 1, 2 if n == 1 else 6):
            items = [('Ebar', j, g)]
            if n == 2:
                for j2 in range(0, 30, 3):
                    for g2 in (0, 7, 14):
                        p = tight.period(items + [('Ebar', j2, g2)], settle, K, 900)
                        hist[p] += 1
                        if p not in (1, 2):
                            print('j', j, 'g', g, 'j2', j2, 'g2', g2, 'period', p, flush=True)
                continue
            p = tight.period(items, settle, K, 900)
            hist[p] += 1
            if p not in (1, 2):
                print('j', j, 'g', g, 'period', p, flush=True)
    print('hist', dict(hist), flush=True)
