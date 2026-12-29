#!/usr/bin/env python3
"""#37 visit map on run lists, checked against simulation."""
import random, sys
M='---0LB_1RB0RC_1LD1RC_0LB0LA'
def parse(m):
    T={}
    for q,row in enumerate(m.split('_')):
        for s in range(2):
            c=row[3*s:3*s+3]
            T[q,s]=None if c[0]=='-' else (int(c[0]),1 if c[1]=='R' else -1,ord(c[2])-65)
    return T
T=parse(M)
def runs(w):
    # w tape order list of 0/1, strip leading zeros; runs of 1 separated by single zeros
    i=0
    while i<len(w) and w[i]==0: i+=1
    w=w[i:]
    if not w: return []
    r=[0]
    for x in w:
        if x==1: r[-1]+=1
        else: r.append(0)
    return r
def visit_sim(w, maxsteps=10**6):
    """from C at blank right of w; return next visit word (tape order, trimmed) or 'halt' or 'closed'/'timeout'"""
    tape={i:x for i,x in enumerate(w)}; pos=len(w); q=2; steps=0
    while steps<maxsteps:
        s=tape.get(pos,0); a=T[q,s]
        if a is None: return 'halt'
        wr,d,nq=a; tape[pos]=wr; pos+=d; q=nq; steps+=1
        if q==2 and pos>max(k for k,v in tape.items() if v or k<=pos-1) and all(tape.get(k,0)==0 for k in range(pos,pos+1)):
            # C at a blank right of the support
            hi=max([k for k,v in tape.items() if v]+[pos-1])
            if pos>hi:
                lo=min([k for k,v in tape.items() if v]+[pos])
                return [tape.get(k,0) for k in range(lo,pos)]
        if q==1 and pos>max([k for k,v in tape.items() if v]+[-10**9]):
            return 'closed'
    return 'timeout'
def vmap(r):
    r=list(r)
    if not r: r=[0]
    b=r[-1]
    if b%3==1: return 'halt'
    if b%3==2:
        k=(b-2)//3
        a=r[-2] if len(r)>=2 else 0
        return (r[:-2] if len(r)>=2 else [])+[a+2*k+3,k]
    c=r[-3] if len(r)>=3 else 0
    a=r[-2] if len(r)>=2 else 0
    return (r[:-3] if len(r)>=3 else [])+[c+2,a+b]
def norm(r):
    # drop leading zero runs (blank)
    while r and r[0]==0: r=r[1:]
    return r
bad=0; n=0
for L in range(1,15):
    for x in range(2**L):
        w=[(x>>i)&1 for i in range(L)]
        s=visit_sim(w)
        v=vmap(runs(w))
        if s=='halt' or v=='halt':
            ok = (s==v)
        elif isinstance(s,str):
            ok=False
        else:
            ok = norm(runs(s))==norm(v)
        n+=1
        if not ok:
            bad+=1
            if bad<10: print('MISMATCH',w,runs(w),s,v)
print(n,'words',bad,'bad')
