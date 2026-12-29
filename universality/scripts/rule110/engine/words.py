"""Interior detectors: which short words never occur in ether, in the
catalogued gliders (every phase), or behind the left front?  A word that
occurs in normal content can't be a halting signal for a detector that
scans the whole row."""
import detsearch as D
from lib import SPEC, glider_word, compose
E = '11111000100110'
def words(s, k): return set(s[i:i + k] for i in range(len(s) - k + 1))
def evolve_words(row, T, k):
    x = int(row, 2); out = set()
    for _ in range(T):
        out |= words(bin(x)[2:], k); x = D.step(x)
    return out
for k in range(3, 9):
    eth = words(E * 4, k)
    gl = set()
    for nm in SPEC:
        if nm == 'gun': continue
        for j in range(SPEC[nm][0]):
            gl |= words(glider_word(nm, j), k)
    front = evolve_words('1', 600, k)
    allw = set(format(i, '0%db' % k) for i in range(2 ** k))
    miss_e = allw - eth
    miss_g = allw - eth - gl
    miss_f = allw - eth - gl - front
    print(k, 'all', len(allw), 'not in ether', len(miss_e), 'not in ether+gliders', len(miss_g),
          sorted(miss_g)[:12], '| also not behind a front from "1"', len(miss_f), sorted(miss_f)[:8])

# which of the missing words have a preimage at all (else they appear only at t = 0)?
from itertools import product
def image(p):
    return ''.join(str(D.step and (110 >> (int(p[i]) * 4 + int(p[i + 1]) * 2 + int(p[i + 2])) & 1)) for i in range(len(p) - 2))
for k in range(5, 9):
    imgs = set(image(''.join(p)) for p in product('01', repeat=k + 2))
    eth = words(E * 4, k)
    gl = set()
    for nm in SPEC:
        if nm == 'gun': continue
        for j in range(SPEC[nm][0]): gl |= words(glider_word(nm, j), k)
    miss = sorted(set(format(i, '0%db' % k) for i in range(2 ** k)) - eth - gl)
    imgs2 = set(image(''.join(p)) for p in product('01', repeat=k + 4) if image(''.join(p))[1:-1] or True)
    # words with a preimage, and with a preimage that itself has a preimage
    two = set()
    for p in product('01', repeat=k + 4):
        p = ''.join(p)
        q = image(p)              # k+2 cells
        if q in imgs or True:
            pass
    has1 = [w for w in miss if w in imgs]
    print(k, 'missing', len(miss), 'with a preimage', len(has1), has1[:10])
