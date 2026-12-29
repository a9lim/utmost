"""Cook's gun in the front's lit stream: does it live?

The gun's word (wall lane, Martinez et al.'s gun(A, f1_1)) cut between two
ES-phase windows and dropped d cells into the ether ahead of a front in
STATE, optionally behind a C2 (an eater shielding it at first).  Reports the
gun's fate: whether a (77, -20)-periodic window is still found near the
gun's predicted position at a list of times.

python3 -I gunfront.py STATE d T t1,t2,... [shield]
"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'left'))
from r110 import ES, from_str, to_str, step
from chain import build_chain
_e = '11111000100110'     # Martinez et al.'s ether rotation (wall/lib.py)
GUN = _e * 3 + '11111010110011101001100101111100000100110' + _e * 3


def gun_word():
    s = GUN
    starts = [i for i in range(len(s) - 13) if s[i:i + 14] == ES]
    a = min(starts); b = max(starts)
    return s[a:b]


def alive_near(rows, t, x_pred, R=60, span=1500):
    hits = []
    for c in range(int(x_pred) - span, int(x_pred) + span):
        if rows[t + 77][c - 20 - R:c - 20 + R] == rows[t][c - R:c + R] and \
           rows[t][c - R:c + R] != rows[t + 7][c - R:c + R] and \
           rows[t + 77 + 3][c - 20 - R:c - 20 + R] == rows[t + 3][c - R:c + R]:
            hits.append(c)
    return (min(hits), max(hits), len(hits)) if hits else None


if __name__ == '__main__':
    st, d, T = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    times = [int(a) for a in sys.argv[4].split(',')]
    shield = len(sys.argv) > 5
    g = gun_word()
    specs = ([('C2', d - 300)] if shield else []) + [(g, d if not shield else 300)]
    D = 700
    row, pos = build_chain(st, D, specs, 2 * T + 600)
    pad = T + 40
    s = '0' * pad + row + '0' * 40
    W = len(s); x = from_str(s); mask = (1 << W) - 1
    keep = set()
    for t in times:
        keep |= {t, t + 3, t + 7, t + 77, t + 80}
    rows = {}
    for t in range(max(keep) + 1):
        if t in keep:
            rows[t] = to_str(x, W)
        x = step(x, mask)
    xg = pad + pos[-1]
    for t in times:
        c = alive_near(rows, t, xg - 20 * t / 77)
        xp = int(xg - 20 * t / 77)
        print(t, '(77,-20)-periodic windows (min, max offset from gun, count):', None if c is None else (c[0] - xp, c[1] - xp, c[2]))
