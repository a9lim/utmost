# For machine M and its mirror: is the left-excursion family in a closed set found by `utmost closed --search`?
import sys,subprocess,re,random,itertools
import os
U=os.environ.get('UTMOST') or os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..','..','target','release','utmost')
def mirror(spec):
    out=[]
    for row in spec.split('_'):
        r=''
        for s in range(2):
            a=row[3*s:3*s+3]
            if a[0]=='-': r+=a
            else: r+=a[0]+('L' if a[1]=='R' else 'R')+a[2]
        out.append(r)
    return '_'.join(out)
def trans(spec):
    T={}
    for q,row in enumerate(spec.split('_')):
        for s in range(2):
            a=row[3*s:3*s+3]
            T[(q,s)]=None if a[0]=='-' else (int(a[0]),a[1],ord(a[2])-65)
    return T
def getcert(spec,start,K=8):
    p=subprocess.run([U,'closed',spec,'--start',start,'--search',str(K),'--side','left','--lean','X'],capture_output=True,text=True,timeout=600)
    m=re.search(r'ofTables 4 2 (\d+) (\d+)\s*\[([^\]]*)\]\s*\[([^\]]*)\]\s*(0x[0-9a-f]+|\d+)',p.stdout)
    if not m: return None,p.stderr.strip()[-200:]
    kL,kR=int(m.group(1)),int(m.group(2))
    dL=[int(x) for x in m.group(3).split(',')];dR=[int(x) for x in m.group(4).split(',')];bits=int(m.group(5),0)
    return (kL,kR,dL,dR,bits),None
def contains_family(cert,q,w):
    kL,kR,dL,dR,bits=cert
    # reachable right classes
    reach={0};ch=True
    while ch:
        ch=False
        for b in list(reach):
            for x in (0,1):
                c=dR[b*2+x]
                if c not in reach: reach.add(c);ch=True
    ok=True
    for b in reach:
        bb=dR[b*2+w]
        i=((0*4+q)*2+0)*kR+bb
        if not (bits>>i)&1: ok=False
    return ok
if __name__!="__main__": pass
if __name__=='__main__':
  spec=sys.argv[1]
  for side,sp in (('L',spec),('R',mirror(spec))):
      T=trans(sp)
      for (q,s),a in sorted(T.items()):
          if a is None or a[1]!='L': continue
          w,_,q2=a
          random.seed(q*2+s)
          suf=''.join(random.choice('01') for _ in range(14))
          start='%s:[0]%d%s'%('ABCD'[q2],w,suf)
          cert,err=getcert(sp,start)
          if cert is None: print(side,'ABCD'[q],s,'->',start,'NO CERT',err); continue
          print(side,'ABCD'[q],s,'->',start,'cert %dx%d'%(cert[0],cert[1]),'family in set:',contains_family(cert,q2,w))
  