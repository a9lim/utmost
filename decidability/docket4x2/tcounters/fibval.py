# Track the Fibonacci value of the tape (weights F_{i+2}, near end least significant) at each round boundary
import sys, itertools, random
def fib(n):
    a,b=1,2
    out=[]
    for i in range(n): out.append(a); a,b=b,a+b
    return out
F=fib(400)
def Z(t): return sum(F[i] for i,c in enumerate(t) if c)
def run(q,w,log):
    t=list(w)+[0]*4
    def get(i):
        while i>=len(t): t.append(0)
        return t[i]
    def setc(i,v):
        while i>=len(t): t.append(0)
        t[i]=v
    def last1():
        for k in range(len(t)-1,-1,-1):
            if t[k]: return k
        return -1
    pos=0; s=q
    log.append(('start',Z(t),last1()))
    while True:
        start=pos
        while True:
            if pos>last1(): log.append(('E',Z(t),last1())); return 'E'
            c=get(pos)
            if s=='B' and c==0: s='C'; pos+=1; continue
            if s=='C' and c==0: setc(pos,1); s='B'; pos+=1; continue
            if s=='C' and c==1:
                if pos==start and start==0: setc(0,0); log.append(('C',Z(t),last1())); return 'C'
                setc(pos-1,1); setc(pos,0); pos+=1; continue
            if s=='B' and c==1:
                nx=get(pos+1)
                if pos==start:
                    if nx==0: setc(pos+1,1); log.append(('B',Z(t),last1())); return 'B'
                    setc(pos+1,0); setc(pos,0); dpos=pos-1
                else:
                    setc(pos-1,0); setc(pos,0); setc(pos+1,1-nx); dpos=pos-2
                break
        log.append(('turn',Z(t),last1()))
        while True:
            if dpos<0: log.append(('D',Z(t),last1())); return 'D'
            c=get(dpos)
            if c==1: setc(dpos,0); dpos-=1; continue
            setc(dpos,1)
            if dpos-1<0: log.append(('A',Z(t),last1())); return 'A'
            if get(dpos-1)==0: log.append(('H',Z(t),last1())); return 'H'
            if dpos-2<0: log.append(('B',Z(t),last1())); return 'B'
            if get(dpos-2)==1:
                setc(dpos-2,0); setc(dpos-1,0); dpos=dpos-3; continue
            else:
                setc(dpos-2,1); setc(dpos-1,1); setc(dpos,0)
                log.append(('bounce',Z(t),last1()))
                pos=dpos+1; s='C'; break
if __name__=='__main__':
    N=int(sys.argv[1])
    worst={}
    import collections
    inc=collections.Counter()
    for n in range(1,N+1):
      for w in itertools.product((0,1),repeat=n):
        if w[-1]==0: continue
        for q in 'BC':
            log=[]; r=run(q,w,log)
            z0=log[0][1]
            bz=[z for k,z,l in log if k=='bounce']
            # check monotone at bounces
            for a,b in zip(bz,bz[1:]):
                inc[b>a]+=1
            mz=max(z for k,z,l in log)
            ratio=mz/z0
            if q not in worst or ratio>worst[q][0]: worst[q]=(ratio,''.join(map(str,w)))
    print(inc, worst)
