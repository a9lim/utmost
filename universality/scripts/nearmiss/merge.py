"""State merges: every transition into state X goes to Y instead. If Y can
do X's work on what X actually reads, X's row is free and the table runs on
one state fewer, with any unread entry free for the halt.

    python3 merge.py PARENT...
"""
import sys
from collections import Counter

import infer as IF
import layouts as LY
import refs as RF
import tm
from nbhd import LAYOUT, SYMS, observe


def merged(spec, x, y):
    tab, nst, nsym = tm.parse(spec)
    out = [None if e is None else (e[0], e[1], y if e[2] == x else e[2]) for e in tab]
    return tm.fmt(out, nst, nsym)


def main():
    for parent in sys.argv[1:]:
        L, P = LAYOUT[parent]
        spec = P[parent]
        syms = SYMS[L.name]
        insts = LY.instances(L, 11, 300)
        r0, e0, _, used0 = observe(spec, L, insts, 60)
        ref = RF.from_rules(IF.infer(r0, e0, syms), syms)
        tab, nst, nsym = tm.parse(spec)
        rows = []
        for x in range(nst):
            for y in range(nst):
                if x == y:
                    continue
                s = merged(spec, x, y)
                r, e, b, used = observe(s, L, insts, 60)
                if r is None:
                    rows.append((x, y, 'broken: ' + b[1]))
                    continue
                bad = sum(1 for cmd, q, q2 in r if ref(cmd, q) not in (None, q2))
                ends = Counter(z[0] for z in e)
                rows.append((x, y, f'records {len(r)} differ {bad} used {len(used)} ends {dict(ends)}'))
        ok = [z for z in rows if not z[2].startswith('broken')]
        print(f'{parent}: {len(rows)} merges, {len(ok)} keep the layout')
        for x, y, msg in ok:
            print(f'   {chr(65 + x)} -> {chr(65 + y)}: {msg}')


if __name__ == '__main__':
    main()
