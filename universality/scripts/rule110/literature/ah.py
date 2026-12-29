"""A + X collision tables for catalogued gliders the supply lane's clean
model lacks (default: Cook's H), via the swap lane's catalog.

python3 -I ah.py [X ...]
"""
import os
import sys
import time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'swap'))
import hreg                                     # noqa: E402,F401
import catalog                                  # noqa: E402

if __name__ == '__main__':
    for X in sys.argv[1:] or ['H']:
        t = time.time()
        seen = catalog.classes('A', X)
        print('A + %s: %d classes (%.1f s)' % (X, len(seen), time.time() - t))
        print('\n'.join(catalog.describe('A', X, seen)), flush=True)
