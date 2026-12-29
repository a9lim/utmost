"""Survey: on each side of each hole, how the real call edges sit with a value measure.

survey.py N [FILE]   (FILE default ../../data/4x2-holes-left.tsv)
Columns: machine side group tails resolved% maxsub edges bad_value(best strata) bad_ext strata
  maxsub    the most sub-visits one cell process makes (a counter loop shows as a large number)
  bad_value edges on which the binary value (near end least significant) does not fall, with the
            best strata on the left-entered states (an edge into a lower stratum is free)
  bad_ext   the same for the extent alone
Tails are every word (no tail DFA): an upper bound on what a closed tail set would see.
"""
import sys, os, itertools, collections
from cg import Side, S, val

N = int(sys.argv[1])
F = sys.argv[2] if len(sys.argv) > 2 else os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'data', '4x2-holes-left.tsv')


def best(sd, cnt):
    L = sd.lent
    bestv = None
    for strata in itertools.product(range(len(L)), repeat=len(L)):
        st = dict(zip(L, strata))
        b = 0
        for (q, q2, falls), c in cnt.items():
            if st[q2] > st[q] or (st[q2] == st[q] and not falls):
                b += c
        if bestv is None or b < bestv[0]:
            bestv = (b, strata)
    return bestv


for line in open(F):
    if line.startswith('#') or line.startswith('machine'):
        continue
    f = line.split()
    spec, grp = f[0], f[1]
    for side in 'LR':
        sd = Side(spec, side)
        sd.dfa = None
        tl = sd.tails(N)
        cv = collections.Counter()
        ce = collections.Counter()
        res = collections.Counter()
        ms = 0
        ne = 0
        for q in sd.lent:
            for w in tl:
                r = sd.visit(q, w)
                res[r[0]] += 1
                if r[0] not in 'RH' or not w:
                    continue
                ed = sd.edges[(q, w)]
                ms = max(ms, len(ed))
                for q2, u in ed:
                    ne += 1
                    cv[(q, q2, val(u) < val(w))] += 1
                    ce[(q, q2, len(u) < len(w))] += 1
        tot = sum(res.values())
        bv = best(sd, cv)
        be = best(sd, ce)
        print('%s\t%s\t%s\t%d\t%.0f\t%d\t%d\t%d\t%d\t%s' % (spec, side, grp, len(tl), 100.0 * (res['R'] + res['H'] + res['E']) / max(1, tot), ms, ne, bv[0], be[0],
              ''.join('%s%d' % (S[q], s) for q, s in zip(sd.lent, bv[1]))), flush=True)
