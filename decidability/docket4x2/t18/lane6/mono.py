import random, re, sys
from sim import T
def runcan(tape,pos,q,fuel):
    t=dict(enumerate(tape)); hist=[]; cans=[]
    for step in range(fuel):
        s=t.get(pos,0)
        if q==2 and s==1 and len(hist)>=8 and hist[-8][0]==0 and hist[-8][2]==1 and hist[-7][0]==1 and hist[-7][2]==0 and hist[-6][0]==2 and hist[-6][2]==1:
            cans.append((pos,dict(t)))
        a=T[(q,s)]
        if a is None: return True,cans
        hist.append((q,pos,s)); w,d,q2=a; t[pos]=w; pos+=d; q=q2
    return False,cans
def feats(t,p):
    ones=[i for i,v in t.items() if v==1]
    lo,hi=min(ones),max(ones)
    w=''.join(str(t.get(i,0)) for i in range(lo,hi+1))
    rr=[len(x) for x in w.split('0') ]  # includes zero-length runs between double zeros
    zr=[len(x) for x in re.split('1+',w) if x]
    f={}
    f['ones']=w.count('1'); f['zeros']=w.count('0'); f['span']=len(w)
    f['runs']=len([x for x in rr if x>0]); f['r1']=rr.count(1); f['r>=3']=len([x for x in rr if x>=3])
    f['z>=2']=len([x for x in zr if x>=2]); f['sum(z-1)']=sum(x-1 for x in zr)
    for pat in ['101','11','00','000','1001','0110','111','10001','010']:
        f['#'+pat]=len(re.findall('(?='+pat+')',w))
    f['lo']=lo; f['hi']=hi
    return f
random.seed(int(sys.argv[1])); N=int(sys.argv[2]); L=int(sys.argv[3])
up={};down={};tot=0
for it in range(N):
    n=random.randint(6,L); tape=[random.randint(0,1) for _ in range(n)]
    h,cans=runcan(tape,random.randint(0,n-1),random.randint(0,3),20000)
    if not h or len(cans)<2: continue
    F=[feats(t,p) for p,t in cans]
    for a,b in zip(F,F[1:]):
        tot+=1
        for k in a:
            if b[k]>a[k]: up[k]=up.get(k,0)+1
            if b[k]<a[k]: down[k]=down.get(k,0)+1
print('pairs',tot)
for k in F[0]: print(f'{k:10s} up {up.get(k,0):6d} down {down.get(k,0):6d}')
