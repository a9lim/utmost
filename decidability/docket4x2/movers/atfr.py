"""atfr.py SPEC CONF CAP [R|L]: print the raw tape at every visit to the right (or left) frontier."""
import sys
from sim import parse
spec,conf,cap=sys.argv[1],sys.argv[2],int(sys.argv[3]); side=sys.argv[4] if len(sys.argv)>4 else 'R'
tm=parse(spec); q,cells=conf.split(':'); q=ord(q)-65; tape={}; pos=0; head=0; i=0
while i<len(cells):
    c=cells[i]
    if c=='[': head=pos; i+=1; continue
    if c==']': i+=1; continue
    tape[pos]=int(c); pos+=1; i+=1
lo=min([p for p in tape if tape[p]]+[head]); hi=max([p for p in tape if tape[p]]+[head])
for t in range(cap):
    x=tape.get(head,0)
    sup=[p for p in tape if tape[p]]
    if x==0 and ((side=='R' and head>max(sup+[-10**9])) or (side=='L' and head<min(sup+[10**9]))):
        a=min(sup+[head]); b=max(sup+[head])
        s=''.join(('ABCD'[q] if p==head else str(tape.get(p,0))) for p in range(min(a,lo),b+1))
        print(f"{t:6d} {head:4d} {s}")
    tr=tm[q,x]
    if tr is None: print(t,'halt'); break
    w,d,q2=tr; tape[head]=w; head+=d; q=q2
