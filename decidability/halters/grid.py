"""Halting grid for a two-parameter family.  usage: grid.py MACHINE 'TEMPLATE' [umax vmax cap]
TEMPLATE is a config with {u} and {v} marking repetition counts, e.g. 'A:(1){u}[0](0){v}22'."""
import sys, re
from harness import *
def expand(tpl, u, v):
    def rep(m):
        n = u if m.group(2) == 'u' else v
        return m.group(1) * n
    return re.sub(r'\(([012]*)\)\{([uv])\}', rep, tpl)
def grid(name, tpl, umax=12, vmax=12, cap=2000000, show=True):
    spec = MACHINES[name]
    cfgs = [cfg_of(expand(tpl, u, v)) for u in range(umax + 1) for v in range(vmax + 1)]
    res = brute(spec, cfgs, cap)
    rows = []
    for u in range(umax + 1):
        rows.append(''.join('H' if res[u * (vmax + 1) + v] >= 0 else '.' for v in range(vmax + 1)))
    if show:
        print(f'{name}  {tpl}   (rows u=0..{umax}, cols v=0..{vmax}; H halts, . no halt within {cap})')
        for u, r in enumerate(rows):
            print(f'  u={u:2d} {r}')
    return rows
if __name__ == '__main__':
    name, tpl = sys.argv[1], sys.argv[2]
    umax = int(sys.argv[3]) if len(sys.argv) > 3 else 12
    vmax = int(sys.argv[4]) if len(sys.argv) > 4 else 12
    cap = int(sys.argv[5]) if len(sys.argv) > 5 else 2000000
    grid(name, tpl, umax, vmax, cap)
