"""#5: at every visit c -> c', either c' starts with a gap = 1 mod 3 (and halts next) or c' has
fewer 1s than c. pot5b.py LEN N RLEN. Few lane, 4x2-few.md section 5."""
import itertools, random, sys
from collections import Counter
from pass5 import onepass, gaps
L, N, RL = map(int, sys.argv[1:4])
cnt = Counter(); bad = []
def chain(r):
    for _ in range(100):
        o, nr, sh, t = onepass(r + '000', 400000)
        if o != 'ret':
            cnt['end ' + o] += 1
            return
        a, b = gaps(r), gaps(nr)
        if b and b[0] % 3 == 1:
            o2, _, _, t2 = onepass(nr + '000', 100)
            cnt['to g1=1mod3, then ' + o2] += 1
            if o2 != 'halt':
                bad.append(('g1=1 not halting', a, b))
        elif len(b) < len(a):
            cnt['fewer 1s by %d' % (len(a) - len(b))] += 1
        else:
            cnt['FAIL'] += 1
            bad.append((a, b))
        r = nr.rstrip('0')
for n in range(L + 1):
    for bits in itertools.product('01', repeat=n):
        r = ''.join(bits)
        if not r or r[-1] == '1':
            chain(r)
random.seed(5)
for _ in range(N):
    p = random.choice([0.1, 0.2, 0.35, 0.5, 0.65])
    chain(''.join('1' if random.random() < p else '0' for _ in range(RL)) + '1')
print(sorted(cnt.items()))
for b in bad[:10]:
    print(b)
