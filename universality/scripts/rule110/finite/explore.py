"""Every derivation of a seed in the phase-exact SRS (wl.py), any order.

From a seed word (objects with world lines) every adjacent approaching
pair may fire next.  The derivations form a DAG on words (a word never
returns exactly: an event moves something irreversibly); this explores all
of it, up to a cap, and reports for each seed whether every derivation is
finite inside the model, the longest, the most times a chosen rule fires
along one derivation, and the end words.

    python3 -I explore.py BASE.pkl COMP.pkl [cap]
runs the compound model's loop core: Ebar + Bbar_w8n25 in class (3, 9),
with an F to the right at every time-phase j and gaps 0..120 step 3 (the
synth lane's pump.py placements).
"""
import os
import sys
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import wl                     # noqa: E402
import st                     # noqa: E402
import srclib                 # noqa: E402


def explore(m, seed, cap=200000, mark=None):
    """DFS over all derivations.  Returns dict with keys:
    n (words), depth (longest derivation), marks (most `mark` firings on
    one derivation), ends (Counter of end type-words), exits (pairs that
    left the model, by type), capped."""
    memo = {}       # word -> (depth, marks)
    ends = Counter()
    exits = Counter()
    capped = [False]
    sys.setrecursionlimit(100000)

    def go(w):
        if w in memo:
            return memo[w]
        if len(memo) >= cap:
            capped[0] = True
            return (0, 0)
        memo[w] = (0, 0)
        best_d, best_m = 0, 0
        any_move = False
        for i, v in m.succ(w):
            if v is None:
                exits[(w[i][0], w[i + 1][0])] += 1
                continue
            any_move = True
            d, k = go(v)
            hit = 0
            if mark is not None:
                (x, vx), (y, vy) = w[i], w[i + 1]
                hit = int((x, y) == mark[:2] and m.klass(x, vx, y, vy) == mark[2])
            best_d = max(best_d, d + 1)
            best_m = max(best_m, k + hit)
        if not any_move:
            ends[' '.join(n for n, _ in w)] += 1
        memo[w] = (best_d, best_m)
        return memo[w]

    d, k = go(tuple(seed))
    return dict(n=len(memo), depth=d, marks=k, ends=ends, exits=exits, capped=capped[0])


if __name__ == '__main__':
    m = wl.Model(sys.argv[1:3])
    cap = int(sys.argv[3]) if len(sys.argv) > 3 else 200000
    v1, v2, out, ok = m.cat[('Ebar', 'Bbar_w8n25')][(3, 9)]
    mark = ('Ebar', 'Bbar_w8n25', (3, 9))
    tally = Counter()
    for j in range(36):
        for gap in range(0, 121, 3):
            try:
                vF = srclib.place_right('Bbar_w8n25', v2, 'F', j, gap)
            except Exception:       # noqa: BLE001
                continue
            seed = [('Ebar', m.canon('Ebar', v1)), ('Bbar_w8n25', m.canon('Bbar_w8n25', v2)),
                    ('F', m.canon('F', vF))]
            r = explore(m, seed, cap, mark)
            tally[(r['marks'], r['capped'])] += 1
            if r['marks'] >= 2 or r['capped']:
                print(j, gap, vF, 'words', r['n'], 'depth', r['depth'], 'core firings', r['marks'],
                      'capped' if r['capped'] else '', dict(r['exits']), flush=True)
    print('(most core firings on one derivation, capped): count', dict(tally))
