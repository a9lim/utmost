#!/usr/bin/env python3
"""Simple TM simulator on a dict tape. sim.py MACHINE CONFIG [STEPS] [mode]
CONFIG like 'C:0101[0]' (blank beyond). mode: all | turns | visits:PATTERN-free"""
import sys
def parse(m):
    T={}
    for q,row in enumerate(m.split('_')):
        for s in range(2):
            c=row[3*s:3*s+3]
            T[q,s]=None if c[0]=='-' else (int(c[0]),1 if c[1]=='R' else -1,ord(c[2])-65)
    return T
def pcfg(t):
    st,rest=t.split(':'); q=ord(st)-65
    l,r=rest.split('['); h,r=r.split(']')
    tape={}
    for i,c in enumerate(l): tape[i-len(l)]=int(c)
    tape[0]=int(h)
    for i,c in enumerate(r): tape[i+1]=int(c)
    return q,tape,0
def show(q,tape,pos,lo=None,hi=None):
    ks=[k for k,v in tape.items() if v] + [pos]
    lo=min(ks) if lo is None else lo; hi=max(ks) if hi is None else hi
    s=''
    for i in range(lo,hi+1):
        c=str(tape.get(i,0))
        s+= ('['+c+']') if i==pos else c
    return chr(65+q)+':'+s
def run(m,cfg,steps):
    T=parse(m); q,tape,pos=pcfg(cfg)
    yield 0,q,tape,pos
    for n in range(1,steps+1):
        a=T[q,tape.get(pos,0)]
        if a is None:
            yield n,-1,tape,pos; return
        w,d,nq=a; tape[pos]=w; pos+=d; q=nq
        yield n,q,tape,pos
if __name__=='__main__':
    m=sys.argv[1]; cfg=sys.argv[2]; steps=int(sys.argv[3]) if len(sys.argv)>3 else 100
    for n,q,tape,pos in run(m,cfg,steps):
        if q<0: print(n,'HALT',show(0,tape,pos)); break
        print(n,show(q,tape,pos))
