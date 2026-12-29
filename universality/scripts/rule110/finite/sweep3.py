"""Every seed of n objects of the model, every placement, every order.

For each word of n types (left to right) with at least one adjacent
approaching pair, symb.py's exploration with every relative placement free
(ether-consistent).  A complete tree is a proof that every phase-exact
derivation from every placement of that word is finite, with the longest
derivation printed.  Seeds whose tree passes the cap are listed.

python3 -I sweep3.py N CAP OUT.tsv BASE.pkl COMP.pkl ...
OUT.tsv: seed, nodes, longest, exits (pair:count), complete|capped
"""
import itertools
import os
import sys
import time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import wl                     # noqa: E402
import symb                   # noqa: E402

if __name__ == '__main__':
    n, cap, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    m = wl.Model(sys.argv[4:])
    sy = symb.Symb(m)
    types = sorted(t for t in m.types if t != 'W')
    t0 = time.time()
    done = capped = 0
    longest = (0, None)
    with open(out, 'w') as f:
        for seed in itertools.product(types, repeat=n):
            if not any(m.approaching(seed[i], seed[i + 1]) for i in range(n - 1)):
                continue
            word = symb.seed_free(m, list(seed))
            r = symb.explore(sy, word, cap)
            done += 1
            capped += r['capped']
            if not r['capped'] and r['depth'] > longest[0]:
                longest = (r['depth'], seed)
            ex = ','.join('%s+%s:%d' % (a, b, c) for (a, b), c in r['exits'].most_common())
            f.write('%s\t%d\t%d\t%s\t%s\n' % (' '.join(seed), r['nodes'], r['depth'], ex or '-',
                                            'capped' if r['capped'] else 'complete'))
            if done % 500 == 0:
                print('%d seeds, %d capped, longest %s, %.0fs' % (done, capped, longest, time.time() - t0),
                      flush=True)
    print('done: %d seeds, %d capped, longest complete derivation %s, %.0fs' % (
        done, capped, longest, time.time() - t0))
