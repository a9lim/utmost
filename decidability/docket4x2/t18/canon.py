# rounds between A4 events, in RLE around the head
import sys
from mtrace import mstep
def rle_str(c,u,lo,hi):
    s=[c.get(i,0) for i in range(lo,hi)]
    out=[];j=0
    while j<len(s):
        k=j
        while k<len(s) and s[k]==s[j]: k+=1
        tok=('a' if s[j] else 'z')+str(k-j)
        if lo+j<=u<lo+k: tok='['+tok+':'+str(u-(lo+j))+']'
        out.append(tok); j=k
    return ' '.join(out)
def canon_run(c,mode,p,maxn=10**6):
    c=dict(c); ev=[]
    for n in range(maxn):
        ones=[i for i in c if c[i]]
        if mode=='C' and all(c.get(i,0)==0 for i in range(p,max(ones+[p])+1)): return ev,'escR'
        if mode=='A' and all(c.get(i,0)==0 for i in range(min(ones+[p]),p+1)): return ev,'escL'
        r,mode,p=mstep(c,mode,p)
        if r=='A2': return ev,'halt'
        if r=='A4': ev.append((p,dict(c)))
    return ev,'run'
if __name__=='__main__':
    w=sys.argv[1]; mode=sys.argv[2]; p=int(sys.argv[3])
    c={i:(1 if ch=='1' else 0) for i,ch in enumerate(w)}
    ev,res=canon_run(c,mode,p)
    print(res,len(ev))
    prev=None
    for i,(u,cc) in enumerate(ev):
        ones=[k for k in cc if cc[k]]
        d='' if prev is None else ('%+d'%(u-prev))
        print('%4d u=%3d %4s  %s'%(i,u,d,rle_str(cc,u,min(ones+[u]),max(ones+[u])+1)))
        prev=u
