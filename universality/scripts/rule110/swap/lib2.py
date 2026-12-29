"""Extended glider library: E^n for n = 4..8 made as E^(n-1) + B -> E^n
(the wall lane's chase catalog), registered under Cook's names."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import st
import catalog
from st import LIB


def _rename(old, new):
    g = LIB.pop(old)
    g.name = new
    LIB[new] = g
    for k, v in list(st._auto.items()):
        if v is g:
            st._auto[k] = g
    return g


def build_En(nmax=8):
    prev = 'E3'
    for n in range(4, nmax + 1):
        name = 'E%d' % n
        if name in LIB:
            prev = name
            continue
        seen = catalog.classes(prev, 'B')
        outs = set(tuple(nm for nm, v in out) for c, (v1, v2, out, ok) in seen.items())
        assert len(outs) == 1 and len(next(iter(outs))) == 1, outs
        _rename(next(iter(outs))[0], name)
        prev = name


build_En()
