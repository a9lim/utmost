# Family containment: does a learned closed set contain {q on s, left = Lw ++ any (or blank), right = Rw ++ any (or blank)}?
import sys,subprocess,re,random
import os
U=os.environ.get('UTMOST') or os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..','..','target','release','utmost')
def getcert(spec,start,side,K=8,to=60):
    try: p=subprocess.run([U,'closed',spec,'--start',start,'--search',str(K),'--side',side,'--lean','X'],capture_output=True,text=True,timeout=to)
    except subprocess.TimeoutExpired: return None
    m=re.search(r'ofTables 4 2 (\d+) (\d+)\s*\[([^\]]*)\]\s*\[([^\]]*)\]\s*(0x[0-9a-f]+|\d+)',p.stdout)
    if not m: return None
    return dict(kL=int(m.group(1)),kR=int(m.group(2)),dL=[int(x) for x in m.group(3).split(',')],dR=[int(x) for x in m.group(4).split(',')],bits=int(m.group(5),0))
def reach(d):
    r={0};ch=True
    while ch:
        ch=False
        for b in list(r):
            for x in (0,1):
                c=d[b*2+x]
                if c not in r: r.add(c);ch=True
    return r
def classes(d,word,anyrest):
    # word nearest-first; automaton reads far end first
    starts=reach(d) if anyrest else {0}
    out=set()
    for b in starts:
        c=b
        for x in reversed(word): c=d[c*2+x]
        out.add(c)
    return out
def contains(c,q,s,Lw,Lany,Rw,Rany):
    for a in classes(c['dL'],Lw,Lany):
        for b in classes(c['dR'],Rw,Rany):
            i=((a*4+q)*2+s)*c['kR']+b
            if not (c['bits']>>i)&1: return False
    return True
def test(spec,q,s,Lw,Lany,Rw,Rany,tries=4):
    for t in range(tries):
        random.seed(t)
        L=list(Lw)+([random.randint(0,1) for _ in range(12)] if Lany else [])
        R=list(Rw)+([random.randint(0,1) for _ in range(12)] if Rany else [])
        start='%s:%s[%d]%s'%('ABCD'[q],''.join(map(str,reversed(L))),s,''.join(map(str,R)))
        for side in (('right','left') if Lany else ('left','right')):
            c=getcert(spec,start,side)
            if c and contains(c,q,s,Lw,Lany,Rw,Rany): return True,start,side,(c['kL'],c['kR'])
    return False,None,None,None
if __name__=='__main__':
    spec=sys.argv[1]; q='ABCD'.index(sys.argv[2]); s=int(sys.argv[3])
    Lw=[int(x) for x in sys.argv[4].rstrip('*')] if sys.argv[4]!='-' else []; Lany=sys.argv[4].endswith('*')
    Rw=[int(x) for x in sys.argv[5].rstrip('*')] if sys.argv[5]!='-' else []; Rany=sys.argv[5].endswith('*')
    if sys.argv[4]=='*': Lw=[];Lany=True
    if sys.argv[5]=='*': Rw=[];Rany=True
    print(test(spec,q,s,Lw,Lany,Rw,Rany))
