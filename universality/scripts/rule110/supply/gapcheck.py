"""Gap classes of the A stream on either side of a gun-borne payload.

Builds Cook's gun with a payload (program lane's gunarr conventions), runs T
steps, identifies every glider right of the gun, and prints the objects in
order with the source-lane class k = (phi(vR - vL) - 10) / 14 of each gap
between consecutive single A's (pristine gun stream: k = 2).

python3 -I gapcheck.py T j:gap[:name] ...
"""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'program'))
sys.path.insert(0, os.path.join(HERE, '..', 'source'))
import gunarr                                   # noqa: E402
from srclib import identify_str, a_gaps          # noqa: E402


def objects(payload, T, span=None):
    row, lead = gunarr.build(payload, T)
    W = len(row)
    x = int(row, 2)
    for t in range(T):
        x = gunarr.step(x)
    Wt = max(W, x.bit_length())
    off = Wt - W
    s = format(x, '0%db' % Wt)
    g = round(gunarr.gun_pos(T)) + lead + off      # string index of the gun
    span = span or (sum(it[1] for it in payload) + 60 * len(payload) + 2500)
    lo, hi = g + 150, min(Wt - 50, g + span)
    ids = identify_str(s, T, -(lead + off), lo, hi)
    return ids, g - lead - off


def parse(args):
    out = []
    for a in args:
        p = a.split(':')
        out.append((int(p[0]), int(p[1]), p[2]) if len(p) == 3 else (int(p[0]), int(p[1])))
    return out


if __name__ == '__main__':
    T = int(sys.argv[1])
    payload = parse(sys.argv[2:])
    ids, g = objects(payload, T)
    ks = a_gaps(ids)
    line = []
    for i, (n, v, ab) in enumerate(ids):
        line.append('%s@%d' % (n, ab[0] - g))
        if i < len(ks):
            line.append('[%s]' % ('-' if ks[i] is None else ks[i]))
    print(' '.join(line))
