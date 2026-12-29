import itertools, collections, functools
from t25f import bounce
def split(L):
    k=0
    while L[2*k:2*k+2]==[0,1]: k+=1
    return k, L[2*k:]
@functools.lru_cache(None)
def phi(J):
    r=bounce([0,1]*3+list(J))
    if r is None: return 'H'
    k2,J2=split(r[1]); return tuple(J2)
c=collections.Counter(); mx=0; worst=None
for n in range(0,13):
    for J in itertools.product([0,1],repeat=n):
        if n and (J[-1]==0 or J[:2]==(0,1)): continue
        x=J; seen=[]; 
        while True:
            if x=='H': c['halt']+=1; break
            if x==(): c['clean']+=1; break
            if x in seen: c['cycle']+=1; print('cycle',J,seen); break
            seen.append(x); x=phi(x)
            if len(seen)>200: c['long']+=1; break
        if len(seen)>mx: mx=len(seen); worst=(J,seen)
print(c, mx); print(worst)
