import sys, random
from sim import parse
def rle(tape,h,q,lo,hi):
    # normalized runs over [lo,hi]; mark head run
    us=[(tape.get(p,0)^(p&1)) for p in range(lo,hi+1)]
    out=[];i=0
    while i<len(us):
        j=i
        while j+1<len(us) and us[j+1]==us[i]: j+=1
        seg=(lo+i,lo+j,us[i])
        s='%d'%(j-i+1)
        if lo+i<=h<=lo+j: s='<%s%s:%d@%d>'%('ABCD'[q],'.#'[us[h-lo]],j-i+1,h-(lo+i))
        out.append(s); i=j+1
    return ' '.join(out)
def run(m,q,tape,h,cap=10**6,every='turn'):
    tm=parse(m); tape=dict(tape); lastd=0
    for t in range(cap):
        nz=[p for p,v in tape.items() if v]
        lo=min(nz+[h])-1; hi=max(nz+[h])+1
        x=tape.get(h,0); tr=tm[q,x]
        if tr is None: print('%6d HALT %s'%(t,rle(tape,h,q,lo,hi))); return t
        w,d,q2=tr
        if d!=lastd: print('%6d %4d %s'%(t,h,rle(tape,h,q,lo,hi)))
        lastd=d
        tape[h]=w; h+=d; q=q2
if __name__=='__main__':
    m=sys.argv[1]; s=sys.argv[2]
    q=ord(s[0])-65; cells=s[2:]; tape={}; pos=0; h=0
    for c in cells:
        if c=='[': h=pos; continue
        if c==']': continue
        tape[pos]=int(c); pos+=1
    run(m,q,tape,h,int(sys.argv[3]) if len(sys.argv)>3 else 10**5)
