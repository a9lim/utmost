"""Batch catalogs: python3 cat_run.py RIGHTS LEFTS (comma lists)."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import catalog
import lib2
rs, ls = sys.argv[1].split(','), sys.argv[2].split(',')
for a in rs:
    for b in ls:
        seen = catalog.classes(a, b)
        print('%s + %s: %d classes' % (a, b, len(seen)))
        print('\n'.join(catalog.describe(a, b, seen)), flush=True)
