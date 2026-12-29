import sys
def parse(spec):
    rows=spec.split('_');T={}
    for q,row in enumerate(rows):
        for s in range(2):
            a=row[3*s:3*s+3]
            T[(q,s)]=None if a[0]=='-' or a[2]=='Z' else (int(a[0]),1 if a[1]=='R' else -1,ord(a[2])-65)
    return T
def run(spec,word,q,p,lim=100000,show=True,lo=None,hi=None):
    T=parse(spec);tape={i:int(c) for i,c in enumerate(word)}
    L=len(word);lo=-3 if lo is None else lo;hi=L+6 if hi is None else hi
    for t in range(lim):
        s=tape.get(p,0)
        if show:
            print('%4d %s '%(t,'ABCD'[q])+''.join(('[%d]' if i==p else ' %d ')%tape.get(i,0) for i in range(lo,hi)))
        a=T[(q,s)]
        if a is None: return 'halt',t
        w,d,nq=a;tape[p]=w;p+=d;q=nq
        if p<lo-30 or p>hi+30: return 'far',t
    return 'lim',lim
if __name__=='__main__':
    spec,word,q,p=sys.argv[1],sys.argv[2],'ABCD'.index(sys.argv[3]),int(sys.argv[4])
    print(run(spec,word,q,p))
