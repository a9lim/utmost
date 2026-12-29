"""Value measures on a side's real call edges.

meas.py SPEC SIDE N [MEAS...]
For each measure, every assignment of strata to the left-entered states (an edge into a lower
stratum is free), the fewest edges on which the measure does not fall, with examples.
Edges from visits that resolve (come back or halt) on nonblank tails of extent <= N.

Measures (mu(q, w), compared as tuples):
  v      the binary value, near end least significant
  e      (extent, v)
  vr     the binary value, far end least significant (lexicographic from the near end after extent)
  v3     the value in base 3 (digits 0, 1)
"""
import sys, itertools, collections
from cg import Side, S, wstr, val


def edges(sd, N):
    E = []
    for q in sd.lent:
        for w in sd.tails(N):
            r = sd.visit(q, w)
            if r[0] not in ('R', 'H') or not w:
                continue
            for i, (q2, u) in enumerate(sd.edges.get((q, w), [])):
                E.append((q, w, i, q2, u))
    return E


def vr(w):
    return int(''.join(map(str, w)) or '0', 2)


MEAS = {
    'v': lambda q, w: (val(w),),
    'e': lambda q, w: (len(w), val(w)),
    'vr': lambda q, w: (len(w), vr(w)),
    'v3': lambda q, w: (val(w, 3),),
}


def best(sd, E, mu, top=3):
    L = sd.lent
    out = []
    for strata in itertools.product(range(len(L)), repeat=len(L)):
        st = dict(zip(L, strata))
        bad = []
        for e in E:
            a, b = st[e[0]], st[e[3]]
            if b < a:
                continue
            if b == a and mu(e[3], e[4]) < mu(e[0], e[1]):
                continue
            bad.append(e)
        out.append((len(bad), strata, bad))
    out.sort(key=lambda r: r[0])
    return out[:top]


if __name__ == '__main__':
    spec, side, N = sys.argv[1], sys.argv[2], int(sys.argv[3])
    ms = sys.argv[4:] or ['v', 'e']
    sd = Side(spec, side)
    E = edges(sd, N)
    print(spec, side, 'N', N, 'edges', len(E))
    for m in ms:
        for nb, strata, bad in best(sd, E, MEAS[m], 2):
            ex = ' '.join('%s:%s#%d->%s:%s' % (S[e[0]], wstr(e[1]), e[2], S[e[3]], wstr(e[4])) for e in bad[:3])
            print('  %-3s bad %5d strata %s  %s' % (m, nb, ''.join('%s%d' % (S[q], s) for q, s in zip(sd.lent, strata)), ex))
