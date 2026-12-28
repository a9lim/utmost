#!/usr/bin/env python3
"""Does the blank half of a trail table pass the second check of Typed?

Notes: ../targets/4x2-trail.md. A trail table (trail.py) has types over two
bases. The blank half is a table of `lean/Utmost/Typed.lean` with `ent` the
pairs the walk asks for; Typed's lemma 1 holds for it as it stands. Its
lemma 2 (visits end) needs check 2, `Grounded`, and the columns `nest` and
`level`. This computes them as Typed's search does (`growsM`, `nestM`) and
runs the four parts of the check (anchor, depth, cond, level).

    trailground.py FILE [LIMIT]     FILE as trail.py --batch prints it
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from trail import find, BLANK, parse, mirror  # noqa: E402


def comps_of(s):
    """Every (t0, x, t, q) of the blank half that check 1 asks for: the run on
    the cell with the visits it makes and the cell at the end."""
    out = []
    for (t0, x), t in s.step.items():
        if s.reps[t][0] != BLANK:
            continue
        for q in range(s.m):
            if (t, q) not in s.ans:
                continue
            calls, c, st, ty, seen = [], x, q, t0, set()
            while True:
                if (c, st, ty) in seen:
                    ans = ('N',)
                    break
                seen.add((c, st, ty))
                a = s.T[(st, c)]
                if a is None:
                    ans = ('H',)
                    break
                w, d, r = a
                if d < 0:
                    ans = ('R', r, s.step[(ty, w)])
                    c = w
                    break
                calls.append((ty, r))
                v = s.ans[(ty, r)]
                c = w
                if v[0] != 'R':
                    ans = v
                    break
                st, ty = v[1], v[2]
            out.append(dict(x=x, t0=t0, t=t, q=q, ans=ans, calls=calls, cell=c))
    return out


def ground(s, K=20000):
    comps = comps_of(s)
    keys = {(c['t'], c['q']) for c in comps}
    # visits that may leave a longer word
    g = set()
    while True:
        add = {(c['t'], c['q']) for c in comps if c['ans'][0] == 'R' and (c['t'], c['q']) not in g and
               (any(cl in g for cl in c['calls']) or (c['x'] == 0 and c['t0'] == 0 and c['cell'] != 0))}
        if not add:
            break
        g |= add
    level = {k for k in keys if k not in g}
    nest = {}
    while True:
        add = {}
        for k in keys:
            if k in nest:
                continue
            best = 0
            for c in comps:
                if (c['t'], c['q']) != k:
                    continue
                if c['ans'][0] == 'N' or not c['calls']:
                    continue
                if any(cl not in nest for cl in c['calls']):
                    best = None
                    break
                best = max(best, 1 + max(nest[cl] for cl in c['calls']))
            if best is not None:
                add[k] = best
        if not add:
            break
        nest.update(add)
    why = []
    for c in comps:
        if c['ans'][0] == 'N':
            continue
        k = (c['t'], c['q'])
        if k in nest and any(nest.get(cl, 10 ** 9) >= nest[k] for cl in c['calls']):
            why.append('depth')
        gflag = False
        for cl in c['calls']:
            if cl not in nest and gflag:
                why.append('cond')
                break
            gflag = gflag or cl not in level
        if k in level and c['ans'][0] == 'R':
            if any(cl not in level for cl in c['calls']):
                why.append('level-calls')
            if c['x'] == 0 and c['t0'] == 0 and c['cell'] != 0:
                why.append('level-blank')
    # the walk's own runs on the front cell, over the blank base
    for (q, t) in s.good:
        if s.reps[t][0] != BLANK:
            continue
        for x in range(2):
            calls, c, st, ty, seen, res = [], x, q, t, set(), None
            while True:
                if (c, st, ty) in seen:
                    res = 'N'
                    break
                seen.add((c, st, ty))
                a = s.T[(st, c)]
                if a is None or a[1] < 0:
                    break
                w, d, r = a
                calls.append((ty, r))
                v = s.ans[(ty, r)]
                c = w
                if v[0] != 'R':
                    res = v[0]
                    break
                st, ty = v[1], v[2]
            if res == 'N':
                continue
            gflag = False
            for cl in calls:
                if cl not in nest and gflag:
                    why.append('front-cond')
                    break
                gflag = gflag or cl not in level
    for q in range(s.m):
        if (0, q) in s.ans and s.ans[(0, q)][0] != 'N':
            r = s.v(q, (), BLANK)
            if r[0] == 'N':
                why.append('anchor')
    return sorted(set(why)), len(keys), len(nest), len(level)


def main():
    path = sys.argv[1]
    limit = int(sys.argv[2]) if len(sys.argv) > 2 else 10 ** 9
    tally, n = {}, 0
    for line in open(path):
        f = line.rstrip('\n').split('\t')
        spec = f[0]
        for side, col in (('L', 1), ('R', 2)):
            if ':' not in f[col]:
                continue
            s, why = find(spec, side, 120)
            if s is None:
                continue
            res = ground(s)
            key = 'pass' if not res[0] else '+'.join(res[0])
            tally[key] = tally.get(key, 0) + 1
            if key != 'pass' and tally[key] <= 2:
                print(spec, side, res)
            break
        n += 1
        if n >= limit:
            break
    print(n, 'machines;', dict(sorted(tally.items(), key=lambda kv: -kv[1])))


if __name__ == '__main__':
    main()
