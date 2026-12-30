import sys, itertools
sys.path.insert(0, '.')
exec(open('r21.py').read().split('for n in range(0, 7)')[0])
from collections import Counter
c = Counter(); ex = {}
for n in range(0, 15):
    for bits in itertools.product('01', repeat=n):
        v = ''.join(bits)
        r = E('B', v)
        if r and r[0] == 'B':
            a, b = strip('1' + v), strip(r[1])
            key = (len(b) - len(a), 'lt' if b < a else ('eq' if a == b else 'gt'))
            # numeric value with cell 1 least significant
            va = int(a[::-1] or '0', 2); vb = int(b[::-1] or '0', 2)
            key = key + ('num<' if vb < va else 'num>=',)
            c[key] += 1; ex.setdefault(key, (a, b))
for k in sorted(c): print(k, c[k], ex[k])
