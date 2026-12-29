#!/usr/bin/env python3
# ntr.py MACHINE CONF [steps] [every|turn]: trace, tape shown normalized (cell XOR parity) as . and #, head as uppercase state letter
import sys
def parse(m):
    tm={}
    for q,p in enumerate(m.split('_')):
        for x in range(2):
            t=p[3*x:3*x+3]
            tm[q,x]=None if t[0]=='-' else (int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
    return tm
def conf(s):
    q,cells=s.split(':'); tape={}; pos=0; head=0; i=0
    while i<len(cells):
        c=cells[i]
        if c=='[': head=pos; i+=1; continue
        if c==']': i+=1; continue
        tape[pos]=int(c); pos+=1; i+=1
    return ord(q)-65,tape,head
m=sys.argv[1]; tm=parse(m); q,tape,head=conf(sys.argv[2]); steps=int(sys.argv[3]) if len(sys.argv)>3 else 500
mode=sys.argv[4] if len(sys.argv)>4 else 'all'
norm = len(sys.argv)>5 and sys.argv[5]=='raw'
lo=min(list(tape)+[head])-3; hi=max(list(tape)+[head])+3
def show():
    s=''
    for p in range(lo,hi+1):
        v=tape.get(p,0)
        ch=str(v) if norm else ('#' if (v^(p&1)) else '.')
        if p==head: ch='ABCD'[q] if (norm and v==0) or (not norm and ch=='.') else 'abcd'[q]
        s+=ch
    return s
lastd=0
for t in range(steps):
    x=tape.get(head,0); tr=tm[q,x]
    if tr is None: print(f'{t:6d} HALT '+show()); break
    w,d,q2=tr
    if mode=='all' or (mode=='turn' and d!=lastd) or (mode.isdigit() and t%int(mode)==0): print(f'{t:6d} {head:4d} '+show())
    lastd=d
    tape[head]=w; head+=d; q=q2; lo=min(lo,head-1); hi=max(hi,head+1)
