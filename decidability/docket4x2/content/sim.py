import sys, random
S='ABCDEFGH'
def parse(spec):
    T={}
    for q,part in enumerate(spec.split('_')):
        for x in range(2):
            a=part[3*x:3*x+3]
            if a[0] in '-' or a[2]=='Z': T[(q,x)]=None
            else: T[(q,x)]=(int(a[0]), -1 if a[1]=='L' else 1, S.index(a[2]))
    return T
def run(T,q,tape,pos,steps,show=False,width=60,every=1):
    tape=dict(tape)
    for t in range(steps):
        if show and t%every==0:
            lo=min(list(tape)+[pos]);hi=max(list(tape)+[pos])
            s=''.join(('[%s%d]'%(S[q],tape.get(i,0)) if i==pos else str(tape.get(i,0))) for i in range(lo,hi+1))
            print('%6d %4d %s'%(t,lo,s))
        x=tape.get(pos,0); a=T[(q,x)]
        if a is None: return ('H',t)
        w,d,q=a; tape[pos]=w; pos+=d
    return ('?',steps)
if __name__=='__main__':
    spec=sys.argv[1]; T=parse(spec)
    cfg=sys.argv[2]  # like B:1101[0]011
    st,rest=cfg.split(':'); l,r=rest.split('['); h,r=r.split(']')
    tape={}
    for i,c in enumerate(reversed(l)): tape[-1-i]=int(c)
    tape[0]=int(h)
    for i,c in enumerate(r): tape[1+i]=int(c)
    print(run(T,S.index(st),tape,0,int(sys.argv[3]),True,every=int(sys.argv[4]) if len(sys.argv)>4 else 1))
