import sys, random
from collections import deque
def parse(spec, reflect=False):
    T={}
    for q,row in enumerate(spec.split('_')):
        for s in range(2):
            c=row[3*s:3*s+3]
            if c=='---': T[(q,s)]=None
            else:
                d=1 if c[1]=='R' else -1
                T[(q,s)]=(int(c[0]), -d if reflect else d, ord(c[2])-65)
    return T
def visit(T,q,word,cap=20000):
    """right margin: head on cell 0 in state q. returns (kind, state, newword, maxpos)"""
    tape=list(word)+[0]*4; pos=0; mx=0
    for t in range(cap):
        if pos>=len(tape): tape.extend([0]*len(tape))
        a=T[(q,tape[pos])]
        if a is None: return ('halt',None,None,mx)
        w,d,q=a; tape[pos]=w; pos+=d
        if pos>mx: mx=pos
        if pos<0:
            while tape and tape[-1]==0: tape.pop()
            return ('back',q,tuple(tape),mx)
    return ('never',None,None,mx)
def side(spec,reflect,maxwords=120):
    T=parse(spec,reflect)
    enter=sorted(set(a[2] for a in T.values() if a and a[1]==1))
    seen={():0}; dq=deque([()]); stats=[]  # (len(word), maxpos, kind)
    closed=True
    while dq:
        w=dq.popleft()
        for q in enter:
            k,q2,nw,mx=visit(T,q,w)
            stats.append((len(w),mx,k,len(nw) if nw is not None else -1))
            if k=='back' and nw not in seen:
                if len(seen)>=maxwords: closed=False; continue
                seen[nw]=1; dq.append(nw)
    maxlen=max(len(w) for w in seen)
    long=[s for s in stats if s[0]>=8 and s[2]=='back']
    far=sum(1 for s in long if s[1]>=s[0]-1)
    grow=[s[3]-s[0] for s in long]
    return dict(closed=closed,n=len(seen),maxlen=maxlen,nlong=len(long),far=far,
                maxgrow=max(grow) if grow else 0, halt=sum(1 for s in stats if s[2]=='halt'), never=sum(1 for s in stats if s[2]=='never'))
def kind(r):
    if r['closed']: return 'fin'
    if r['maxlen']<12: return 'ctr'
    if r['nlong']==0: return 'long?'
    f=r['far']/r['nlong']
    return ('deep' if f>=0.5 else 'mid' if f>=0.15 else 'near')
if __name__=='__main__':
    L=[l.split()[0] for l in open(sys.argv[1])]
    if len(sys.argv)>2:
        random.seed(int(sys.argv[3]) if len(sys.argv)>3 else 1225)
        L=random.sample(L,int(sys.argv[2]))
    for spec in L:
        l=side(spec,True); r=side(spec,False)
        print(spec, 'L:%s n=%d max=%d far=%d/%d'%(kind(l),l['n'],l['maxlen'],l['far'],l['nlong']), 'R:%s n=%d max=%d far=%d/%d'%(kind(r),r['n'],r['maxlen'],r['far'],r['nlong']))
