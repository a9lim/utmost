import sys, collections
import tm, layouts as LY
from parents import P73, P37
for L, P in ((LY.L73, P73), (LY.L37, P37)):
    insts = LY.instances(L, 1, 400)
    for name, spec in P.items():
        tab, nst, nsym = tm.parse(spec)
        M = tm.Machine(tab, nst, nsym)
        ends = collections.Counter(); cmdok = 0; ncmd = 0
        for c, w in insts:
            recs, end = LY.run(M, L, c, w)
            ends[end[0] if end[0] != 'broken' else 'broken:' + end[1]] += 1
            for k, (cmd, q, q2) in enumerate(recs):
                ncmd += 1; cmdok += cmd == c[k % len(c)]
        print(f'{name:6s} {dict(ends)} cmds {cmdok}/{ncmd} used {len(M.used_set())}')
