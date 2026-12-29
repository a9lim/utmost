"""Check each catalogued pair found every collision class: the number of
classes is |det(P1, P2)| / gcd-lattice index, i.e. the index of the
lattice spanned by both periods inside the lattice of joint ether
consistency (v2 - v1 must keep the ethers matched: one residue mod 14 of
x + 4t).  Count = |p1 d2 - d1 p2| / 14.

python3 -I coverage.py CAT.pkl ...
"""
import pickle
import sys

bad = 0
tot = 0
for pk in sys.argv[1:]:
    d = pickle.load(open(pk, 'rb'))
    lib = d['lib']
    for (x, y), seen in d['data'].items():
        p1, d1 = lib[x][3], lib[x][4]
        p2, d2 = lib[y][3], lib[y][4]
        det = abs(p1 * d2 - d1 * p2)
        want = det // 14
        tot += 1
        if len(seen) != want:
            bad += 1
            print('%s + %s: found %d classes, expected %d (det %d)' % (x, y, len(seen), want, det))
print(tot, 'pairs,', bad, 'with a class count off')
