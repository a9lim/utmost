"""Is Rule 110's left edge, cut against ether, a glider gun?
Runs ether exposed to zeros on the left, then for one emitted defect checks
that its neighbourhood repeats after 3 steps shifted 2 cells right (the A
period), and measures the emission period at a fixed offset behind the edge.
Usage: python gun110.py T phase
"""
import sys
from track110 import segs
def F(a,b,c): return (110 >> (a*4+b*2+c)) & 1
E=[0,0,0,1,0,0,1,1,0,1,1,1,1,1]
T=int(sys.argv[1]); phase=int(sys.argv[2])
P=14*((2*T)//14+40); off=T+5
x=[0]*off+(E*(P//14+2))[phase:phase+P]; n=len(x)
hist={}
for t in range(1,T+1):
    x=[F(x[i-1] if i else 0,x[i],x[i+1] if i+1<n else 0) for i in range(n)]
    if t>=T-70: hist[t]=x[:]
# defects at T-70
edge=next(i for i in range(n) if hist[T-70][i])
d=segs(hist[T-70],edge,n-T)
print('defects at', T-70, [(a-off,b-a) for a,b in d][:12])
# take the 3rd defect (well clear of the edge); test A period (3, +2)
a,b=d[3]
w=hist[T-70][a-10:b+10]; w3=hist[T-67][a-8:b+12]
print('pattern repeats after 3 steps shifted +2:', w==w3)
# emission count: defects crossing a fixed offset behind the edge per time
def count_between(t0,t1):
    c=[]
    for t in range(t0,t1):
        e=next(i for i in range(n) if hist[t][i])
        dd=segs(hist[t],e,n-T)
        c.append(len([1 for (p,q) in dd if p-e>200]))
    return c
c=count_between(T-70,T-6)
print('number of defects deeper than 200 behind the edge, t =',T-70,'..',T-7,':',c)
