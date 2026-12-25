import sys,re
from fractions import Fraction as Fr
sys.path.insert(0,'scratch')
from margin import parse, visit, deque
US=['1','01','10','001','010','100','011','101','110','0']
def split(w):
    """w (str) -> (x,u,n,y) with the longest periodic body"""
    best=None
    for u in US:
        for m in re.finditer('(?:%s)+'%u,w):
            n=len(m.group(0))//len(u)
            key=(n*len(u),-len(u),-m.start())
            if best is None or key>best[0]: best=(key,(w[:m.start()],u,n,w[m.end():]))
    return best[1] if best else (w,'1',0,'')
def table(spec,reflect,N=36,cap=60000):
    T=parse(spec,reflect)
    enter=sorted(set(a[2] for a in T.values() if a and a[1]==1))
    # BFS words to get types
    seen={():0}; dq=deque([()]); types={}
    while dq:
        w=dq.popleft()
        for q in enter:
            k,q2,nw,mx=visit(T,q,w)
            if k=='back' and nw not in seen and len(seen)<120:
                seen[nw]=1; dq.append(nw)
    for w in seen:
        x,u,n,y=split(''.join(map(str,w)))
        if n*len(u)>=8 and len(x)<=4 and len(y)<=4: types[(x,u,y)]=types.get((x,u,y),0)+1
    rules={}
    for (x,u,y) in types:
        for q in enter:
            data=[]
            for n in range(0,N+1):
                w=tuple(int(c) for c in x+u*n+y)
                k,q2,nw,mx=visit(T,q,w,cap)
                if k=='back':
                    x2,u2,n2,y2=split(''.join(map(str,nw)))
                    data.append(('b',q2,x2,u2,y2,n2,mx>=len(w)-1))
                else: data.append((k,))
            rules[(q,x,u,y)]=fit(data,N)
    return types,rules
def fit(data,N):
    for M in (1,2,3,4,5,6,8,9,10,12):
        out=[]; ok=True
        for r in range(M):
            pts=[(n,data[n]) for n in range(r,N+1,M) if n>=N//2-6]
            kinds=set(d[:5] if d[0]=='b' else d for n,d in pts)
            if len(kinds)!=1: ok=False;break
            d=pts[0][1]
            if d[0]!='b': out.append((r,d[0])); continue
            (n1,d1),(n2,d2)=pts[0],pts[1]
            a=Fr(d2[5]-d1[5],n2-n1); b=d1[5]-a*n1
            if any(a*n+b!=d[5] for n,d in pts): ok=False;break
            out.append((r,'b',d[1],d[2],d[3],d[4],a,b,all(d[6] for n,d in pts)))
        if ok: return (M,out)
    return None
def show(spec,reflect,side):
    types,rules=table(spec,reflect)
    lines=[]; slopes=set()
    for (q,x,u,y),f in sorted(rules.items()):
        head='%s %s:[%s|%s^n|%s]'%(side,'ABCD'[q],x,u,y)
        if f is None: lines.append(head+' ?? no fit'); slopes.add('?'); continue
        M,out=f
        parts=[]
        for o in out:
            if o[1]!='b': parts.append('%d:%s'%(o[0],o[1]))
            else:
                r,_,q2,x2,u2,y2,a,b,far=o
                slopes.add(str(a) if (u2==u) else '%s(%s>%s)'%(a,u,u2))
                parts.append('%d:%s[%s|%s|%s]%sn%+s%s'%(r,'ABCD'[q2],x2,u2,y2,a,b,'' if far else '~'))
        lines.append(head+' mod%d '%M+' ; '.join(parts))
    return slopes,lines
if __name__=='__main__':
    verbose=len(sys.argv)>2
    for line in open(sys.argv[1]):
        p=line.split(); spec=p[0]
        res=[]
        for reflect,side,tag in ((True,'L',p[1]),(False,'R',p[5])):
            if 'deep' in tag or 'mid' in tag:
                s,l=show(spec,reflect,side); res.append((side,s,l))
        print(spec,' '.join('%s{%s}'%(sd,','.join(sorted(s))) for sd,s,l in res))
        if verbose:
            for sd,s,l in res:
                for x in l: print('   ',x[:200])
