import itertools, collections
from t25f import bounce
def split(L):
    k=0
    while L[2*k:2*k+2]==[0,1]: k+=1
    return k, L[2*k:]
s=lambda L: ''.join(map(str,L))
res={}
for n in range(1,11):
    for J in itertools.product([0,1],repeat=n):
        J=list(J)
        if J[-1]==0 or J[:2]==[0,1]: continue
        for k in (4,5):
            r=bounce([0,1]*k+J)
            if r is None: out='HALT'
            else:
                k2,J2=split(r[1]); out=(k2-k, s(J2))
            res[(s(J),k)]=out
# consistency across k
diff=[J for (J,k) in res if k==4 and res[(J,4)]!=res[(J,5)]]
print('k-dependent', len(diff), diff[:5])
c=collections.Counter()
for (J,k),o in res.items():
    if k!=4: continue
    if o=='HALT': c['halt']+=1
    else: c[(o[0], len(o[1])-len(J))]+=1
print(c)
for J in ['1','11','101','1001','111','1101','10001','100001','1011','10011']:
    print(J, res.get((J,4)))
print('--- growth cases')
for (J,k),o in sorted(res.items(), key=lambda x: len(x[0][0])):
    if k!=4 or o=='HALT': continue
    if len(o[1])-len(J) > -1 and not (o[0]==1 and o[1]=='0'+J[1:]):
        print(J, o)
