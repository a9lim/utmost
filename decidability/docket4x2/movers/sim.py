import sys, itertools
def parse(m):
    tm={}
    for q,p in enumerate(m.split('_')):
        for x in range(2):
            t=p[3*x:3*x+3]
            tm[q,x]=None if t[0]=='-' else (int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
    return tm
def run(tm,q,tape,head,cap):
    tape=dict(tape)
    for t in range(cap):
        x=tape.get(head,0); tr=tm[q,x]
        if tr is None: return t
        w,d,q2=tr; tape[head]=w; head+=d; q=q2
    return None
def worst(m,L,cap=100000):
    tm=parse(m); best=(0,None)
    for bits in itertools.product((0,1),repeat=L):
        tape={i:b for i,b in enumerate(bits)}
        for h in range(L):
            for q in range(4):
                t=run(tm,q,tape,h,cap)
                if t is None: print('NOHALT',bits,h,q); continue
                if t>best[0]: best=(t,(q,bits,h))
    return best
if __name__=='__main__':
    m=sys.argv[1]
    for L in map(int,sys.argv[2:]):
        t,(q,bits,h)=worst(m,L)
        s=''.join(('[%d]'%b if i==h else str(b)) for i,b in enumerate(bits))
        print(L,t,'ABCD'[q]+':'+s)
