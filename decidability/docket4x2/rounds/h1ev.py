import sys, random
from h1 import run
def events(w,q,p,cap=10**7):
    tape={i:int(c) for i,c in enumerate(w)}
    out=[]
    def show(t,tape,q,pos,ev,s):
        if (q==0 and s==1 and 'L' in ev) or (q==2 and s==0 and 'R' in ev):
            ks=[i for i,v in tape.items() if v]; lo=min(ks+[pos]); hi=max(ks+[pos])
            st=''.join(str(tape.get(i,0)) for i in range(lo,hi+1))
            out.append((t,'L' if q==0 else 'R',st,pos-lo))
    r=run(tape,q,p,cap=cap,show=show)
    return r[0],out
if __name__=='__main__':
    w=sys.argv[1]; q='ABCD'.index(sys.argv[2]); p=int(sys.argv[3])
    t,out=events(w,q,p)
    for (tt,e,s,h) in out: print('%7d %s %s[%s]%s'%(tt,e,s[:h],s[h],s[h+1:]))
    print('halt',t)
