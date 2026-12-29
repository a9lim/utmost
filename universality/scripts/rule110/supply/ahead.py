"""Gliders ahead of (left of) Cook's gun.  The gun's B's overtake or meet
them first; an Ebar is crossed by every B and kicks an A2 back right
(wall lane: Ebar + B -> B' Ebar A2), so the gun is hit from the front by its
own reflected B's: a cavity whose output port would be the gun's A stream.

For each glider X, phase j and gap, runs T steps and reports the gun-frame
period of the window [gun - left, gun + right] (1: X gone or inert, 7:
gun dead, None: not periodic, e.g. X drifting), plus whether the A stream
right of the gun is still the pristine k = 2 stream (gap classes).

python3 -I ahead.py T X[,X...] gaps(lo:hi:step) [left] [right]
"""
import os
import sys
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'program'))
sys.path.insert(0, os.path.join(HERE, '..', 'wall'))
sys.path.insert(0, os.path.join(HERE, '..', 'source'))
import gunarr                                    # noqa: E402
from lib import compose, SPEC                    # noqa: E402
from srclib import identify_str, a_gaps          # noqa: E402


def build(X, j, gap, T):
    lead = T + 400
    items = [('g', X, j, 0), ('g', 'gun', 0, gap), ('wall', 3, int(0.7 * T) + 600)]
    row = compose(items, lead=lead)
    # absolute x = 0 at the gun word's first cell
    from lib import glider_word
    xw = len(glider_word(X, j))
    g0 = row.index(glider_word('gun', 0), lead)
    return row, g0


def run(X, j, gap, T, K=60, left=600, right=300):
    row, g0 = build(X, j, gap, T + 77 * K)
    W = len(row)
    x = int(row, 2)
    wins = []
    Ttot = T + 77 * K
    for t in range(Ttot + 1):
        if t >= T and (t - T) % 77 == 0:
            Wt = max(W, x.bit_length())
            off = Wt - W
            s = format(x, '0%db' % Wt)
            gpos = g0 + 28 - 20 * (t // 77) + off
            wins.append(s[gpos - left:gpos + right])
        if t == Ttot:
            break
        x = gunarr.step(x)
    per = None
    for p in range(1, K // 2):
        if all(wins[i] == wins[i + p] for i in range(len(wins) - p)):
            per = p
            break
    # stream right of the gun at the end
    ids = identify_str(s, Ttot, 0, gpos + 120, min(len(s) - 40, gpos + 1500))
    ks = [k for k in a_gaps(ids) if k is not None]
    return per, Counter(ks)


if __name__ == '__main__':
    T = int(sys.argv[1])
    Xs = sys.argv[2].split(',')
    lo, hi, stp = (int(z) for z in sys.argv[3].split(':'))
    left = int(sys.argv[4]) if len(sys.argv) > 4 else 600
    right = int(sys.argv[5]) if len(sys.argv) > 5 else 300
    for X in Xs:
        hist = Counter()
        p = SPEC[X][0]
        for j in range(p):
            for gap in range(lo, hi, stp):
                per, ks = run(X, j, gap, T, left=left, right=right)
                hist[per] += 1
                tag = '' if per in (1, 7) else '  <--'
                print(X, j, gap, 'period', per, 'stream', dict(ks), tag, flush=True)
        print('==', X, dict(hist), flush=True)
