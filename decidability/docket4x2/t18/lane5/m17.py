# T17 = 1LA0LB_0LC---_0RA1RD_1LD0RC ; raw sim + canonical detection
import random, sys
T = {(0,0):(1,-1,0),(0,1):(0,-1,1),(1,0):(0,-1,2),(1,1):None,
     (2,0):(0,1,0),(2,1):(1,1,3),(3,0):(1,-1,3),(3,1):(0,1,2)}
def runs_of(t, p, hi):
    w=''.join(str(t.get(i,0)) for i in range(p,hi+1)).rstrip('0')
    if not w: return []
    return [len(x) for x in w.split('0')]
def run(tape, pos, q, fuel=20000):
    t=dict(enumerate(tape)); lo,hi=0,len(tape)-1
    hi=max(hi,pos); lo=min(lo,pos)
    hi0=hi; ev=[]  # events: ('can', step, runs, overshoot) / ('grow', step)
    prev=[]
    for step in range(fuel):
        s=t.get(pos,0)
        # canonical: C on 1 reached by D1 from p-1 where previous-previous was the turn: detect via history
        if q==2 and s==1 and len(prev)>=8 and prev[-8][0]==0 and prev[-8][2]==1 and prev[-7][0]==1 and prev[-7][2]==0 and prev[-6][0]==2 and prev[-6][2]==1:
            rhi=max([i for i,v in t.items() if v==1]+[pos])
            ev.append(('can',step,pos,runs_of(t,pos,rhi), hi-hi0))
        a=T[(q,s)]
        if a is None: return 'halt',step,ev,hi-hi0,lo,t
        prev.append((q,pos,s))
        w,d,q2=a; t[pos]=w; pos+=d; q=q2
        if pos>hi: hi=pos; ev.append(('grow',step,pos,None,hi-hi0))
        if pos<lo: lo=pos
    return 'fuel',fuel,ev,hi-hi0,lo,t
if __name__=='__main__':
    random.seed(int(sys.argv[1])); L=int(sys.argv[2]); N=int(sys.argv[3]); minov=int(sys.argv[4])
    shown=0
    for _ in range(N):
        n=random.randint(4,L)
        tape=[random.randint(0,1) for _ in range(n)]
        q=random.randint(0,3); pos=random.randint(0,n-1)
        r=run(tape,pos,q)
        if r[0]=='halt' and r[3]>=minov and shown<6:
            shown+=1
            print('HALT step',r[1],'ov',r[3],'start',''.join(map(str,tape)),'q',q,'pos',pos)
            for e in r[2]:
                if e[0]=='grow': print('   GROW at step',e[1],'pos',e[2],'ov',e[4])
                else: print('   can',e[1],'p',e[2],e[3])
