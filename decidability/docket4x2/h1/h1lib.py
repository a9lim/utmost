# H1 C-macro library. C at p reads (T[p],T[p+1]):
# 01 -> 10, p+2 ; 11 -> 10, p-1 ; 10 -> halt ; 00 -> 11, walk left over 1s from p-1 to first 0 x, T[x]=1, p=x-1
UN=['001101111','01111']
def mstep(T,p):
    a=T.get(p,0); b=T.get(p+1,0)
    if a==0 and b==1: T[p]=1;T[p+1]=0; return p+2
    if a==1 and b==1: T[p]=1;T[p+1]=0; return p-1
    if a==1 and b==0: return None
    T[p]=1;T[p+1]=1;x=p-1
    while T.get(x,0)==1: x-=1
    T[x]=1; return x-1
def until_lv(T,p,maxn=10**6):
    """from C at p, run to the next first-of-pair LV (C at p' reading 0100.., blank left); (T,p',n) or (T,None,n) on halt"""
    n=0
    while n<maxn:
        if n>0 and T.get(p,0)==0 and T.get(p+1,0)==1 and T.get(p+2,0)==0 and T.get(p+3,0)==0:
            ks=[i for i,v in T.items() if v]
            if min(ks)==p+1: return T,p,n
        p=mstep(T,p); n+=1
        if p is None: return T,None,n
    raise Exception('fuel')
def prefix_len(Q):
    i=0
    while True:
        for u in UN:
            if Q.startswith(u,i): i+=len(u); break
        else: return i
def rle(s):
    out=[]; i=0
    while i<len(s):
        j=i
        while j<len(s) and s[j]==s[i]: j+=1
        out.append((s[i],j-i)); i=j
    return out
def blocks(R):
    r=rle(R); bl=[]; i=0
    while i<len(r):
        z=r[i][1] if r[i][0]=='0' else 0
        if r[i][0]=='0': i+=1
        o=r[i][1] if i<len(r) and r[i][0]=='1' else 0
        if o: i+=1
        bl.append((z,o))
    return bl
def bl(s):
    s=s.rstrip('0'); return ' '.join('%d.%d'%b for b in blocks(s)) if s else '-'
def tapeQ(Q):
    T={0:0,1:1}
    for i,c in enumerate(Q): T[i+2]=int(c)
    return T
def Qof(T,p):
    hi=max(i for i,v in T.items() if v)
    return ''.join(str(T.get(i,0)) for i in range(p+2,hi+1))
def evolve(Q, k=8):
    T=tapeQ(Q); p=0; out=[]
    for it in range(k):
        T,p2,n=until_lv(T,p)
        if p2 is None: out.append('HALT(%d)'%n); break
        Q2=Qof(T,p2); d=prefix_len(Q2)
        out.append('%d:[%d]%s'%(n,p2+2+d,bl(Q2[d:])))
        p=p2
    return out
