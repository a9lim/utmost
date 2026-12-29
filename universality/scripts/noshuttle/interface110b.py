"""Structure behind the 2/3-speed front when ether meets a zero left background.
Segments the row at time T into maximal ether stretches (factors of the ether
word) and the defects between them. Usage: python interface110b.py T phase
"""
import sys
def F(a,b,c): return (110 >> (a*4+b*2+c)) & 1
E=[0,0,0,1,0,0,1,1,0,1,1,1,1,1]
T=int(sys.argv[1]); phase=int(sys.argv[2])
P=14*((2*T)//14+40)
off=T+5
x=[0]*off+(E*(P//14+2))[phase:phase+P]
n=len(x)
for t in range(T):
    x=[F(x[i-1] if i else 0,x[i],x[i+1] if i+1<n else 0) for i in range(n)]
edge=next(i for i in range(n) if x[i])
s=''.join(map(str,x))
ES=''.join(map(str,E))*4
# greedy: at each position find the longest ether factor starting there
i=edge; segs=[]
lim=n-T-2
while i<lim:
    L=0
    # longest k with s[i:i+k] a factor of periodic ether
    lo,hi=0,lim-i
    # binary search not valid (factor property is monotone in k) -> it is monotone
    while lo<hi:
        mid=(lo+hi+1)//2
        w=s[i:i+mid]
        ok = mid<=14 or all(w[j]==w[j+14] for j in range(mid-14))
        ok = ok and (w[:min(mid,28)] in ES*2 if mid>0 else True)
        if ok: lo=mid
        else: hi=mid-1
    if lo>=28:
        segs.append(('ether',i-edge,lo)); i+=lo
    else:
        if segs and segs[-1][0]=='defect': segs[-1]=('defect',segs[-1][1],segs[-1][2]+1)
        else: segs.append(('defect',i-edge,1))
        i+=1
for sg in segs[:40]: print(sg)
