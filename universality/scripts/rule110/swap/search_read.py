"""Leader (A's) against a character (Ebar's): what comes out.

Enumerates leaders of 1-3 single A's (gaps 0..G cells, every A phase) and
characters of 1-2 Ebar's (gaps over two ether periods, every Ebar phase),
runs each, and sorts outputs by velocity class:
  R  right-movers (A family, D)     S  stationary (C)
  E  E-speed (E^n, Ebar)            L  other left-movers (B, Bbar, G, F, H)
A "clean read" has no R and no S.  Prints the distinct outcome multisets
with a count and an example placement.
python3 search_read.py NA NE [G]"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import st, lib2
from st import LIB
import catalog


def vclass(name):
    if name.startswith('?'):
        return '?'
    fam = LIB[name].fam
    return {'A': 'R', 'D': 'R', 'C': 'S', 'E': 'E', 'Ebar': 'E'}.get(fam, 'L')


def run(spec, T=None):
    items, t0 = st.chain(spec)
    span = items[-1][1][1] - items[0][1][1]
    T = T or int(span / 0.93) + 900
    out, ok = catalog.collide(items, T)
    return items, out, ok


def sig(out):
    by = {}
    for n, v in out:
        by.setdefault(vclass(n), []).append(n)
    return tuple((k, tuple(by[k])) for k in sorted(by))


if __name__ == '__main__':
    NA, NE = int(sys.argv[1]), int(sys.argv[2])
    G = int(sys.argv[3]) if len(sys.argv) > 3 else 40
    import itertools
    seen = {}
    a_specs = []
    for js in itertools.product(range(3), repeat=NA):
        for gaps in itertools.product(range(0, G + 1, 2), repeat=NA - 1):
            a_specs.append([('A', js[0], 0)] + [('A', j, g) for j, g in zip(js[1:], gaps)])
    e_specs = []
    for j in range(0, 30, 1):
        for g in range(40, 54):
            if NE == 1:
                e_specs.append([('Ebar', j, g)])
            else:
                for j2 in range(0, 30, 3):
                    for g2 in range(14, 42, 2):
                        e_specs.append([('Ebar', j, g), ('Ebar', j2, g2)])
    n = 0
    for asp in a_specs:
        for esp in e_specs:
            try:
                items, out, ok = run(asp + esp)
            except ValueError:
                continue
            n += 1
            s = sig(out) + (('ok', ok),)
            if s not in seen:
                seen[s] = (items, out)
    print('%d runs, %d outcomes' % (n, len(seen)))
    for s, (items, out) in sorted(seen.items(), key=lambda kv: str(kv[0])):
        clean = not any(k in ('R', 'S', '?') for k, _ in s if k != 'ok')
        print('%s %s   e.g. %s' % ('CLEAN' if clean else '     ', s, items))
