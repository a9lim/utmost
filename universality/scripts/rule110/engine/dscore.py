"""Score detector candidates from a detsearch log: put the halt on the entry
the hits reached, leave other free entries undefined (reaching one counts
against the machine), and count over every N-cell wall context (behind 56
ether cells) for H rounds: done / halt / fail / undef; then the hit battery
and quiet rows.  dscore.py m n vals logfile N H"""
import sys, re
from collections import Counter
import detsearch as D
from lib import compose
m, n, vals, log, N, H = int(sys.argv[1]), int(sys.argv[2]), [int(c) for c in sys.argv[3]], sys.argv[4], int(sys.argv[5]), int(sys.argv[6])
Lb = 'ABCDEFGH'
txt = open(log).read().split('\n')
cands = []
for i, l in enumerate(txt):
    if l.startswith('CANDIDATE'):
        spec = l.split()[1]
        ent = re.search(r'entry (\w)(\d)', txt[i + 1])
        q, s = Lb.index(ent.group(1)), int(ent.group(2))
        parts = spec.split('_')
        p = parts[q]
        parts[q] = p[:3 * s] + '---' + p[3 * s + 3:]
        cands.append('_'.join(parts))
cands = sorted(set(cands))
def parse(spec):
    t = []
    for part in spec.split('_'):
        for k in range(n):
            a = part[3 * k:3 * k + 3]
            t.append(None if a == '...' else 'H' if a == '---' else (int(a[0]), 1 if a[1] == 'R' else -1, Lb.index(a[2])))
    return t
S = D.Search(m, n, vals, [], 60)
eth = compose([('ether', 0, 70), ('wall', 3, 0)])[:56]
hits = D.hits_small()
qs = D.make_quiet(40, 120, seed=11)
print(len(cands), 'candidates', flush=True)
for spec in cands:
    t = parse(spec)
    c = Counter()
    for x in range(1 << (N - 1)):
        row = (eth + format(x * 2 + 1, '0%db' % N)).lstrip('0')
        c[S.run(t, row, H, D.rows_of(row, H + 2), None, True)[0]] += 1
    hc = Counter()
    for nm, j, gap, row, tdev in hits:
        hc[(nm[0], S.run(t, row, tdev + 60, D.rows_of(row, tdev + 60), None, True)[0])] += 1
    qc = Counter(S.run(t, w, 120, D.rows_of(w, 120), None, True)[0] for w in qs)
    print(spec, 'contexts', dict(c), 'hits', dict(hc), 'quiet', dict(qc), flush=True)
