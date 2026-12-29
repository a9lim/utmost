import sys
import tm, layouts as LY, infer as IF
from parents import P73, P37
NAMES73 = {1: '0', 2: '1'}
NAMES37 = {3: 's', 4: 't', 5: 'S', 6: 'T'}
for L, P, names, syms in ((LY.L73, P73, NAMES73, (1, 2)), (LY.L37, P37, NAMES37, (3, 4, 5, 6))):
    insts = LY.instances(L, 1, 300)
    for name, spec in P.items():
        if len(sys.argv) > 1 and name not in sys.argv[1:]:
            continue
        tab, nst, nsym = tm.parse(spec)
        M = tm.Machine(tab, nst, nsym)
        allrecs, ends = [], []
        for c, w in insts:
            recs, end = LY.run(M, L, c, w)
            allrecs += recs; ends.append(end)
        print('==', name, spec)
        print(IF.show(IF.infer(allrecs, ends, syms), names))
