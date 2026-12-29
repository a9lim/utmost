import random, itertools,sys
from mtrace import mstep
def events(c,mode,p,maxn=10**6):
    c=dict(c); ev=[]
    for n in range(maxn):
        o=[i for i in c if c[i]]
        lo=min(o+[p]); hi=max(o+[p])
        if mode=='C' and all(c.get(i,0)==0 for i in range(p,hi+1)): return 'escR',ev
        if mode=='A' and all(c.get(i,0)==0 for i in range(lo,p+1)): return 'escL',ev
        mn=min(o) if o else 10**9; mx=max(o) if o else -10**9
        r,mode,p=mstep(c,mode,p)
        if r=='A2': return 'halt',ev
        o2=[i for i in c if c[i]]
        if r=='A4' and min(o2)<mn: ev.append(('L',p,dict(c)))
        if r=='C3' and max(o2)>mx: ev.append(('R',p,dict(c)))
    return 'run',ev
def word(c):
    o=[i for i in c if c[i]]; return ''.join('1' if c.get(i,0) else '0' for i in range(min(o),max(o)+1)),min(o)
if __name__=='__main__':
    w=sys.argv[1]; mode=sys.argv[2]; p=int(sys.argv[3])
    c={i:(1 if ch=='1' else 0) for i,ch in enumerate(w)}
    res,ev=events(c,mode,p)
    print(res)
    for k,pp,cc in ev:
        wd,mn=word(cc); print(k,pp-mn,wd)
