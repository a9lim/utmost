#!/usr/bin/env python3
"""dflp: `evlp.py`'s linear-programming rank search with position features.

    dflp.py MACHINE [--dfa COMP,...] [--events E,...] [--cross] [--closed LINE]
            [--out CERTS] [--max-levels K] [-v]

`evlp.py` fixes the side vectors and finds each level's `W` by linear
programming. Its features count cells and measure the distance back to the
last cell of some kind (reset counters). The defect machines
(`4x2-defects.md`) want a rank that reads *where* the nearest wall is, and how
long the run beyond it is, which are not counts. Here, for each event set `S`
of side-automaton transitions (`wall`: a cell equal to the one beyond it,
`one`, `zero`), the vector carries, next to the total `t` of cells read since
the first nonblank:

- `c_S`, the number of `S` cells;
- `d_S`, the cells read since the last `S` cell (a reset counter);
- `p_S`, the value of `t` at the last `S` cell (where it is, counted from the
  far end), a copy: `p := t + 1` at an `S` cell, kept otherwise;
- `y_S`, the length of the gap between the last two `S` cells, a copy of
  `d_S` taken as it resets.

All four are linear with entries in {0, 1}, so a level is still a `Rank.lean`
level, and `W` is linear in the features (with `--cross`, bilinear). The
certificate line is `evlp.py`'s, checked again by `utmost rank 4 2 --certs`.
"""
import sys
import os

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import evlp  # noqa: E402

N_SYMS = evlp.N_SYMS

EVENT_SETS = ('wall', 'one', 'zero')
EVENTS = list(EVENT_SETS)
WITH_COUNTS = False
# exponential features: 'pow' P = 2^t - 1, 'ez'/'eo' sum of 2^index over the
# zeros/ones (index from the far end, so the far end is least significant),
# 'hz'/'ho' Horner over zeros/ones (the far end most significant)
EXPS = []
# phase sums: S_r = sum of 2^index over the ones after the last 0 whose count
# since that 0 is = r + 1 mod 3 (needs the 'z3' component)
PHASES = False
COMPS_NOW = []


def features(k, delta, states, nearest):
    pairs = [(a, x) for a in range(k) for x in range(N_SYMS) if (a, x) != (0, 0)]
    sets = {}
    if nearest is not None:
        sets['wall'] = frozenset(p for p in pairs if p[0] != 0 and p[1] == nearest(states[p[0]]))
    sets['one'] = frozenset(p for p in pairs if p[1] == 1)
    sets['zero'] = frozenset(p for p in pairs if p[1] == 0)
    out = [('total', frozenset(pairs))]
    if WITH_COUNTS:
        for p in pairs:
            out.append(('count', frozenset([p])))
    if EXPS or PHASES:
        out.append(('pow',))
        for e in EXPS:
            out.append((e,))
    if PHASES:
        # the z3 component's state after reading (a, x): 1 after a 0, 1 + (ones since) % 3 ... see COMPONENTS
        zi = COMPS_NOW.index('z3')
        for r in range(3):
            add = frozenset(p for p in pairs if p[1] == 1 and states[delta[p[0] * N_SYMS + p[1]]][zi] == 1 + r)
            reset = frozenset(p for p in pairs if p[1] == 0)
            out.append(('S', r, add, reset))
    for name in EVENTS:
        S = sets.get(name)
        if not S:
            continue
        out.append(('cnt', S))
        out.append(('d', S, name))
        out.append(('p', S, name))
        out.append(('y', S, name))
    return out


def side_matrix(feat, offset, d, a, x, left):
    """l' = l . A (left) or r' = A . r (right); A as {(i, j): v} in left orientation,
    transposed for the right."""
    A = {(i, i): 1 for i in range(d)}
    idx = {}
    for f, ft in enumerate(feat):
        idx[ft[:1] + ft[2:] if ft[0] in ('d', 'p', 'y') else ft] = offset + f
    xsym = {'ez': 0, 'eo': 1, 'hz': 0, 'ho': 1}
    blank = (a, x) == (0, 0)
    tot = idx[('total', feat[0][1])]

    def setk(i, j, v):
        key = (i, j) if left else (j, i)
        if v:
            A[key] = v
        else:
            A.pop(key, None)

    if not blank:
        setk(0, tot, 1)
    for f, ft in enumerate(feat):
        c = offset + f
        kind = ft[0]
        if kind == 'total':
            continue
        if kind == 'S':
            if (a, x) in ft[3]:
                setk(c, c, 0)
            elif (a, x) in ft[2]:
                setk(idx[('pow',)], c, 1)
                setk(0, c, 1)
            continue
        if kind == 'pow':
            if not blank:
                setk(c, c, 2)
                setk(0, c, 1)
            continue
        if kind in ('ez', 'eo'):
            if not blank and x == xsym[kind]:
                setk(idx[('pow',)], c, 1)
                setk(0, c, 1)
            continue
        if kind in ('hz', 'ho'):
            if not blank:
                setk(c, c, 2)
                if x == xsym[kind]:
                    setk(0, c, 1)
            continue
        if kind in ('count', 'cnt'):
            if not blank and (a, x) in ft[1]:
                setk(0, c, 1)
            continue
        S, name = ft[1], ft[2]
        ev = (a, x) in S
        if kind == 'd':
            if ev:
                setk(c, c, 0)
            elif not blank:
                setk(0, c, 1)
        elif kind == 'p':
            if ev:
                setk(c, c, 0)
                setk(tot, c, 1)
                setk(0, c, 1)
        elif kind == 'y':
            if ev:
                dc = idx[('d', name)]
                setk(c, c, 0)
                setk(dc, c, 1)
                setk(0, c, 1)
    return A


evlp.features = features
evlp.COMPONENTS['z3'] = (0, lambda s, x: 0 if (s == 0 and x == 0) else (1 if x == 0 else 1 + (s % 3)), None)
evlp.COMPONENTS['m3'] = (0, lambda s, x: 0 if (s == 0 and x == 0) else (s % 3) + 1, None)
evlp.COMPONENTS['m2'] = (0, lambda s, x: 0 if (s == 0 and x == 0) else (s % 2) + 1, None)
evlp.COMPONENTS['n4'] = (0, lambda s, x: ((s & 7) << 1) | x, lambda s: s & 1)
evlp.COMPONENTS['n5'] = (0, lambda s, x: ((s & 15) << 1) | x, lambda s: s & 1)
evlp.COMPONENTS['n6'] = (0, lambda s, x: ((s & 31) << 1) | x, lambda s: s & 1)
evlp.side_matrix = side_matrix


def main():
    global EVENTS, WITH_COUNTS, PHASES
    a = sys.argv[1:]
    if not a:
        sys.exit(__doc__)
    spec = a[0]
    comps, cross, closed, out, maxl, verbose = ['nb', 'n1'], False, None, None, 60, False
    i = 1
    while i < len(a):
        if a[i] == '--dfa':
            comps = a[i + 1].split(','); i += 2
        elif a[i] == '--events':
            EVENTS = a[i + 1].split(','); i += 2
        elif a[i] == '--exp':
            EXPS[:] = a[i + 1].split(','); i += 2
        elif a[i] == '--phases':
            PHASES = True; i += 1
        elif a[i] == '--counts':
            WITH_COUNTS = True; i += 1
        elif a[i] == '--cross':
            cross = True; i += 1
        elif a[i] == '--closed':
            closed = a[i + 1]; i += 2
        elif a[i] == '--out':
            out = a[i + 1]; i += 2
        elif a[i] == '--max-levels':
            maxl = int(a[i + 1]); i += 2
        elif a[i] == '-v':
            verbose = True; i += 1
        else:
            sys.exit('unknown ' + a[i])
    COMPS_NOW[:] = comps
    P = evlp.Problem(spec, comps, cross, closed, None)
    if verbose:
        print('%s: sides %dx%d, d=%d, %d classes, %d transitions' % (
            spec, P.kL, P.kR, P.d, P.classes, len(P.trans)), file=sys.stderr)
    levels, live, why = P.search(maxl, verbose)
    if why == 'ok':
        line = P.cert_line(levels)
        dims = [P.level_tables(x)[0] for x in levels]
        print('%s\tOK\t%s\t%d levels\tdims %s' % (spec, ','.join(comps), len(levels), dims))
        if out:
            with open(out, 'a') as f:
                f.write(line + '\n')
    else:
        print('%s\tNO\t%s\t%s after %d levels, %d live' % (spec, ','.join(comps), why, len(levels), len(live)))
        if verbose:
            for t in live[:60]:
                print('  ' + evlp.describe(P, t), file=sys.stderr)


if __name__ == '__main__':
    main()
