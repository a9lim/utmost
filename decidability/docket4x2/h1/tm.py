import sys
SPEC='---0LB_1LC1LB_1RD0RA_1LB0RC'
def parse(spec):
    tab={}
    for qi,part in enumerate(spec.split('_')):
        for s in range(2):
            a=part[3*s:3*s+3]
            if a[0] in '-': tab[(qi,s)]=None
            else: tab[(qi,s)]=(int(a[0]),a[1],ord(a[2])-65)
    return tab
TAB=parse(SPEC)
def run(tape,h,q,maxs=10**6,trace=False,lo=None,hi=None):
    T=dict(tape)
    for s in range(maxs):
        if trace:
            ks=[k for k,v in T.items() if v]+[h]
            a=min(ks) if lo is None else lo; b=max(ks) if hi is None else hi
            print('%5d %s'%(s,''.join(('['+'ABCD'[q] if i==h else '')+str(T.get(i,0))+(']' if i==h else '') for i in range(a,b+1))))
        act=TAB[(q,T.get(h,0))]
        if act is None: return s,T,h,q
        w,d,q2=act
        T[h]=w; h+= -1 if d=='L' else 1; q=q2
    return None,T,h,q
if __name__=='__main__':
    w=sys.argv[1]; q='ABCD'.index(sys.argv[2]) if len(sys.argv)>2 else 0
    hpos=w.index('['); w=w.replace('[','').replace(']','')
    tape={i:int(c) for i,c in enumerate(w)}
    run(tape,hpos,q,trace=True,maxs=int(sys.argv[3]) if len(sys.argv)>3 else 400)
