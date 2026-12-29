"""Track defects (non-ether stretches) emitted when ether meets a zero left
background. Prints defect start positions (absolute) at several times."""
import sys
def F(a,b,c): return (110 >> (a*4+b*2+c)) & 1
E=[0,0,0,1,0,0,1,1,0,1,1,1,1,1]
ES=''.join(map(str,E))*4
def segs(x, lo, hi):
    s=''.join(map(str,x)); out=[]; i=lo
    while i<hi:
        a,b=0,hi-i
        while a<b:
            m=(a+b+1)//2; w=s[i:i+m]
            ok=(m<=14 or all(w[j]==w[j+14] for j in range(m-14))) and (w[:min(m,28)] in ES*2)
            if ok: a=m
            else: b=m-1
        if a>=28: i+=a
        else:
            if out and out[-1][1]==i: out[-1]=(out[-1][0],i+1)
            else: out.append((i,i+1))
            i+=1
    return out
def main():
    T=int(sys.argv[1]); phase=int(sys.argv[2]); times=[int(v) for v in sys.argv[3].split(',')]
    P=14*((2*T)//14+40); off=T+5
    x=[0]*off+(E*(P//14+2))[phase:phase+P]; n=len(x)
    for t in range(1,T+1):
        x=[F(x[i-1] if i else 0,x[i],x[i+1] if i+1<n else 0) for i in range(n)]
        if t in times:
            edge=next(i for i in range(n) if x[i])
            d=segs(x,edge,n-t-2)
            print(t,'edge',edge-off,'defects',[(a-off,b-a) for a,b in d][:14])
if __name__ == "__main__":
    main()
