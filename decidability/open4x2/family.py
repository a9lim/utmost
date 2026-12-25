"""Halting behaviour of a parametrised family of start configurations.

  python3 family.py SPEC TEMPLATE [-u A:B] [-v A:B] [--cap N] [--times]

TEMPLATE is a configuration with repeated groups, e.g. 'D:[0](0){u}(1){v}1':
'(x){u}' is x repeated u times.  With one parameter the output is a list of
halting times; with two it is a grid, u down and v across, 'H' for a halt and
'.' for no halt within the cap (or the times with --times).
"""
import argparse
import re
import sys

from harness import brute, cfg_of


def expand(template, **kw):
    return re.sub(r'\(([01]*)\)\{(\w+)\}', lambda m: m.group(1) * kw[m.group(2)], template)


def times(spec, template, us, vs, cap):
    cfgs = [cfg_of(expand(template, u=u, v=v)) for u in us for v in vs]
    out = brute(spec, cfgs, cap)
    return [[out[i * len(vs) + j] for j in range(len(vs))] for i in range(len(us))]


def main():
    ap = argparse.ArgumentParser(prefix_chars='+-')
    ap.add_argument('-u', default='0:12')
    ap.add_argument('-v', default=None)
    ap.add_argument('--cap', type=int, default=10**7)
    ap.add_argument('--times', action='store_true')
    # the machine text may start with '-', so it is taken before option parsing
    spec, template = sys.argv[1], sys.argv[2]
    a = ap.parse_args(sys.argv[3:])
    a.spec, a.template = spec, template
    rng = lambda s: range(int(s.split(':')[0]), int(s.split(':')[1]) + 1)
    us = rng(a.u)
    vs = rng(a.v) if a.v else [0]
    tab = times(a.spec, a.template, us, vs, a.cap)
    if a.v is None:
        for u, row in zip(us, tab):
            print('u=%-3d %s  %s' % (u, expand(a.template, u=u, v=0) if u <= 12 else '', row[0] if row[0] >= 0 else 'no halt'))
    else:
        print('      v=' + ' '.join('%*d' % (9 if a.times else 1, v % (10 if not a.times else 10**9)) for v in vs))
        for u, row in zip(us, tab):
            if a.times:
                print('u=%-4d  ' % u + ' '.join('%9s' % (t if t >= 0 else '.') for t in row))
            else:
                print('u=%-4d  ' % u + ' '.join('H' if t >= 0 else '.' for t in row))


if __name__ == '__main__':
    main()
