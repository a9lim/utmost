"""Which B rules an adjacent-plus-pairs Phi can make strict alone, and the
Farkas certificate for one that it can't.

    python3 -I adjcert.py 'RULE HEAD'|each CAT.pkl ...
"""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import adj                               # noqa: E402

if __name__ == '__main__':
    head = sys.argv[1]
    pk = sys.argv[2:]
    rules, cyc = adj.load(pk)
    var, rows, free, own = adj.build(rules)
    heads = adj.B_HEADS if head == 'each' else [head]
    for h in heads:
        rhs = [(-1 if (lab[0] == 'S' and lab[1] == h) else 0) for co, r, lab, _n in rows]
        res = adj.solve(var, rows, rhs, free)
        print('%-66s %s' % (h, 'strict possible' if res.status == 0 else 'no'), flush=True)
        if res.status != 0 and head != 'each':
            f = adj.farkas(var, rows, rhs, free, own[h])
            print(f.message)
            sup = sorted(((f.x[i], rows[i][2]) for i in range(len(rows)) if f.x[i] > 1e-9),
                         key=lambda t: -t[0])
            print('support %d rows, weight %.3f' % (len(sup), f.x.sum()))
            for w, lab in sup[:200]:
                print('  %8.4f  %s' % (w, ' | '.join(str(a) for a in lab)))
