# M2 visit macro-simulator in block form; trace rounds.
import sys
def visit(q, w, trace=False):
    t=list(w)
    def g(i): return t[i] if i<len(t) else 0
    def s_(i,v):
        while i>=len(t): t.append(0)
        t[i]=v
    def L(): 
        for k in range(len(t)-1,-1,-1):
            if t[k]: return k
        return -1
    log=[]
    if q=='D':
        if g(0)==0: s_(0,1); return 'A',t,log
        s_(0,0); return 'D',t,log
    if q=='C':
        if g(0)==1: s_(0,0); return 'C',t,log
        s_(0,1); i=1
    else:
        i=0
        if g(0)==1:
            if g(1)==0: s_(1,1); return 'B',t,log
            s_(1,0); s_(0,0); return 'D',t,log
    s=i
    while True:
        # right sweep from B at i
        while True:
            if i>L(): return 'E',t,log
            if g(i)==1: break
            k=0
            while g(i+1+k)==1: k+=1
            if i+k+1>L(): return 'E',t,log
            for j in range(k): s_(i+j,1)
            s_(i+k,0); s_(i+k+1,1); i+=k+2
        ti=i; grow = (i==L())
        s_(i-1,0) if i-1>=0 else None
        s_(i,0); s_(i+1,1-g(i+1))
        d=i-2
        while True:
            if d<0: res='D'; break
            if g(d)==1: s_(d,0); d-=1; continue
            s_(d,1)
            if d-1<0: res='A'; break
            if g(d-1)==0: return 'H',t,log
            if d-2<0: res='B'; break
            if g(d-2)==1: s_(d-2,0); s_(d-1,0); d-=3; continue
            s_(d-2,1); s_(d-1,1); s_(d,0); res=None; break
        if trace: log.append((s,ti,grow,d,''.join('1' if x else '.' for x in t[:L()+1])))
        if res: return res,t,log
        i=d; s=d
def strip(t):
    t=list(t)
    while t and t[-1]==0: t.pop()
    return tuple(t)
if __name__=='__main__':
    q=sys.argv[1]; w=[int(c) for c in sys.argv[2]]
    r,t,log=visit(q,w,True)
    print('     ', ''.join('1' if x else '.' for x in w))
    for s,ti,gr,d,tape in log:
        print('%3d %3d %s %3s %s'%(s,ti,'G' if gr else ' ',d,tape))
    print(r, ''.join('1' if x else '.' for x in strip(t)))
