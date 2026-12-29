import sys, random
sys.path.insert(0,__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'..','counters3'))
import audit
SPEC='0LA1LB_0RC1RB_1LA0RD_0RB---'
T=audit.parse(SPEC)
PATS=audit.load(__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'..','triage','sets','')+SPEC+'.evctr2')
def tstr(tape,pos,q,lo,hi):
    s=''.join(('['+str(tape[i])+']') if i==pos else str(tape[i]) for i in range(lo,hi+1))
    return 'ABCD'[q]+':'+s
def runone(q,cells,pos,N=200000,off=600):
    L=len(cells)+2*off; tape=[0]*L
    for i,c in enumerate(cells): tape[off+i]=c
    pos+=off
    hi=max([i for i in range(L) if tape[i]]+[pos])
    lastsweep=None
    events=[]
    for t in range(N):
        if t%4==0 and audit.member(PATS,q,tape,pos): return 'enter',t,events
        if pos<=2 or pos>=L-3: return 'edge',t,events
        a=T[q,tape[pos]]
        if a is None: return 'halt',t,events
        if q==0 and tape[pos]==1:
            lastsweep=(t,pos-1,tstr(tape,pos,q,max(0,pos-40),hi+1))
        if q==2 and tape[pos]==0 and pos>hi:
            if not audit.member(PATS,q,tape,pos):
                lo=min([i for i in range(L) if tape[i]]+[pos])
                events.append((t,tstr(tape,pos,q,lo,pos+1),lastsweep))
        w,d,q2=a; tape[pos]=w; pos+=d; q=q2
        if w==1 and pos-d>hi: hi=pos-d
    return 'fuel',N,events
if __name__=='__main__':
    rng=random.Random(int(sys.argv[2])); n=int(sys.argv[1])
    cnt={}
    for k in range(n):
        span=rng.randint(3,26); cells=[rng.randint(0,1) for _ in range(span)]
        q=rng.randint(0,3); pos=rng.randrange(span)
        res,t,ev=runone(q,cells,pos)
        cnt[(res,len(ev))]=cnt.get((res,len(ev)),0)+1
        if len(ev)>=int(sys.argv[3]):
            print("START",tstr(cells,pos,q,0,span-1),res,t)
            for e in ev: print('   front t=%d %s\n      sweep-start %s'%(e[0],e[1],e[2]))
    print(sorted(cnt.items()))
