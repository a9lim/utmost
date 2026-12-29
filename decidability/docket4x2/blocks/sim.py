import sys, random
def parse(spec):
    T={}
    for q,row in enumerate(spec.split('_')):
        for s in range(2):
            c=row[3*s:3*s+3]
            T[q,s]=None if c[0]=='-' else (int(c[0]),-1 if c[1]=='L' else 1,ord(c[2])-65)
    return T
def show(q,tape,pos,lo,hi):
    out=[]
    for i in range(lo,hi+1):
        c=str(tape.get(i,0))
        out.append(('['+c+']') if i==pos else c)
    return chr(65+q)+':'+''.join(out)
def run(spec,q,tape,pos,steps,cb=None):
    T=parse(spec)
    for t in range(steps):
        a=T[q,tape.get(pos,0)]
        if a is None: return ('halt',t,q,tape,pos)
        if cb: cb(t,q,tape,pos)
        w,d,n=a; tape[pos]=w; pos+=d; q=n
    return ('run',steps,q,tape,pos)
if __name__=='__main__':
    spec=sys.argv[1]; steps=int(sys.argv[2])
    tape={}; lo=[0];hi=[0]
    def cb(t,q,tape,pos):
        if pos<lo[0] or pos>hi[0]:
            lo[0]=min(lo[0],pos);hi[0]=max(hi[0],pos)
            print(t,show(q,tape,pos,lo[0],hi[0]))
    run(spec,0,tape,0,steps,cb)
