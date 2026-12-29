import itertools
from t25orb import phi
s=lambda J: ''.join(map(str,J)) if J!='H' else 'H'
for n in range(3,10):
    for J in itertools.product([0,1],repeat=n):
        if J[:3]!=(0,0,0) or J[-1]==0: continue
        print(s(J), '->', s(phi(J)))
