import sys,subprocess,re,random
from famcheck import mirror,trans,contains_family,U
def getcert(spec,start,K=8,to=20):
    try:
        p=subprocess.run([U,'closed',spec,'--start',start,'--search',str(K),'--side','left','--lean','X'],capture_output=True,text=True,timeout=to)
    except subprocess.TimeoutExpired: return None
    m=re.search(r'ofTables 4 2 (\d+) (\d+)\s*\[([^\]]*)\]\s*\[([^\]]*)\]\s*(0x[0-9a-f]+|\d+)',p.stdout)
    if not m: return None
    kL,kR=int(m.group(1)),int(m.group(2))
    dL=[int(x) for x in m.group(3).split(',')];dR=[int(x) for x in m.group(4).split(',')];bits=int(m.group(5),0)
    return (kL,kR,dL,dR,bits)
def side_ok(sp):
    T=trans(sp);res=[]
    for (q,s),a in sorted(T.items()):
        if a is None or a[1]!='L': continue
        w,_,q2=a;ok=False
        for seed in range(2):
            random.seed(100*q+10*s+seed)
            suf=''.join(random.choice('01') for _ in range(14))
            cert=getcert(sp,'%s:[0]%d%s'%('ABCD'[q2],w,suf))
            if cert and contains_family(cert,q2,w): ok=True;break
        res.append(ok)
    return all(res),sum(res),len(res)
spec=sys.argv[1]
l=side_ok(spec);r=side_ok(mirror(spec))
print(spec,'L',l,'R',r,flush=True)
