"""Every seed of n objects of the model, every placement, every order.

For each word of n types (left to right) with at least one adjacent
approaching pair, symb.py's exploration with every relative placement free
(ether-consistent).  A complete tree is a proof that every phase-exact
derivation from every placement of that word is finite, with the longest
derivation printed.  Seeds whose tree passes the cap are listed.

A branch deeper than MAXD events is cut and the seed marked: `cavity` when
two thirds of the words of the first cut branch hold the C3 (or G1) cavity
(cavity.py), whose phase-exact tree is infinite along one nested chain of
cosets, the 3-adic limit z = 0, which is acausal; `deep` otherwise.  Rerun
on the same OUT.tsv resumes after the seeds it already has.

python3 -I sweep3.py N CAP MAXD OUT.tsv BASE.pkl COMP.pkl ...
OUT.tsv: seed, nodes, longest, exits (pair:count), complete|capped|cavity|deep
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
    n, cap, maxd, out = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    m = wl.Model(sys.argv[5:])
    CAV = ('C3 A_w4n12 Ebar', 'C3 Bbar_w10n19 F', 'C3 A_w4n12 A F',
           'G1 A_w4n12 Ebar', 'G1 Bbar_w10n19 F', 'G1 A_w4n12 A F')
    have = set()
    if os.path.exists(out):
        have = {l.split('\t')[0] for l in open(out)}
    sy = symb.Symb(m)
    types = sorted(t for t in m.types if t != 'W')
    t0 = time.time()
    done = capped = 0
    longest = (0, None)
    with open(out, 'a') as f:
        for seed in itertools.product(types, repeat=n):
            if not any(m.approaching(seed[i], seed[i + 1]) for i in range(n - 1)):
                continue
            if ' '.join(seed) in have:
                continue
            word = symb.seed_free(m, list(seed))
            r = symb.explore(sy, word, cap, maxd=maxd)
            if r['deep_path']:
                inside = sum(any(c in wd for c in CAV) for wd in r['deep_path'])
                tag = 'cavity' if inside >= 2 * len(r['deep_path']) // 3 else 'deep'
            else:
                tag = None
            done += 1
            capped += r['capped'] or tag == 'deep'
            if not r['capped'] and not tag and r['depth'] > longest[0]:
                longest = (r['depth'], seed)
            ex = ','.join('%s+%s:%d' % (a, b, c) for (a, b), c in r['exits'].most_common())
            f.write('%s\t%d\t%d\t%s\t%s\n' % (' '.join(seed), r['nodes'], r['depth'], ex or '-',
                                            'capped' if r['capped'] else tag or 'complete'))
            f.flush()
            if done % 500 == 0:
                print('%d seeds, %d capped, longest %s, %.0fs' % (done, capped, longest, time.time() - t0),
                      flush=True)
    print('done: %d seeds, %d capped, longest complete derivation %s, %.0fs' % (
        done, capped, longest, time.time() - t0))
