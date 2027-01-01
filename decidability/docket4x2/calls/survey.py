#!/usr/bin/env python3
"""Which open (4, 2) holes have a closed scan grammar? For each hole, start state, lam of
length <= 2 and direction, infer the tree (infer.py) and report the closed ones with their
sizes. Output: survey.tsv."""
import sys, itertools
sys.setrecursionlimit(10000)
from infer import parse, mirror, phases_rho, infer, closed, leaves, Unknown

lams = [[]] + [[a] for a in range(2)] + [list(t) for t in itertools.product(range(2), repeat=2)]
def one(spec):
    rows = []
    m, n, T0 = parse(spec)
    found = 0
    for dr, T in (('R', T0), ('L', mirror(T0))):
        for s0 in range(m):
            for lam in lams:
                rho, kinds, counts = phases_rho(T, n, s0, lam, samples=600, maxlen=12,
                                                budget=5000)
                if not rho or kinds.get('ret', 0) < 50:
                    continue
                try:
                    tree = infer(T, s0, lam, rho, sorted(rho), maxsteps=300, maxnodes=3000)
                except (Unknown, RecursionError):
                    continue
                if not closed(tree):
                    continue
                lv = dict(leaves(tree))
                found += 1
                rows.append(f"{spec}\t{dr}\t{chr(65+s0)}\t{''.join(map(str,lam))}\t"
                          f"{''.join(chr(65+q) for q in sorted(rho))}\t"
                          f"{','.join(chr(65+q)+':'+''.join(map(str,r)) for q,r in sorted(rho.items()))}\t"
                          f"{lv}\n")
    return spec, found, rows

if __name__ == '__main__':
    from multiprocessing import Pool
    holes = [l.split('\t')[0] for l in open(sys.argv[1]) if l.strip() and not l.startswith('#')]
    skip = set(sys.argv[3].split(',')) if len(sys.argv) > 3 else set()
    holes = [h for h in holes if h not in skip]
    out = open(sys.argv[2], 'w')
    out.write('machine\tdir\ts0\tlam\tphases\trho\tsizes\n')
    with Pool(int(__import__('os').environ.get('P', '8'))) as pool:
        for spec, found, rows in pool.imap_unordered(one, holes):
            out.writelines(rows)
            out.flush()
            print(spec, found, flush=True)
