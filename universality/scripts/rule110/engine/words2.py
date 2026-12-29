"""For the 4- and 5-words that ether lacks: which catalogued gliders carry
them, and which fronts make them (fronts of random seeds, by the left
lane's six eventual states, sampled after the transient)."""
import random
import detsearch as D
from lib import SPEC, glider_word
E = '11111000100110'
def words(s, k): return set(s[i:i + k] for i in range(len(s) - k + 1))
for k in (4, 5, 6):
    eth = words(E * 4, k)
    carriers = {}
    for nm in SPEC:
        if nm == 'gun': continue
        for j in range(SPEC[nm][0]):
            for w in words(glider_word(nm, j), k) - eth:
                carriers.setdefault(w, set()).add(nm)
    # fronts: random seeds, words within 60 cells of the left end, t in [2000, 2400]
    rng = random.Random(5)
    front_w = {}
    for sd in range(40):
        row = '1' + ''.join(rng.choice('01') for _ in range(rng.randrange(0, 30))) + '1'
        x = int(row, 2)
        for t in range(2400):
            if t >= 2000:
                s = bin(x)[2:][:60]
                for w in words(s, k) - eth:
                    front_w.setdefault(w, set()).add(sd)
            x = D.step(x)
    print('k=%d: %d words not in ether' % (k, len(carriers)))
    for w in sorted(carriers):
        print('  ', w, 'gliders:', ','.join(sorted(carriers[w])), '| fronts making it: %d/40' % len(front_w.get(w, ())))
