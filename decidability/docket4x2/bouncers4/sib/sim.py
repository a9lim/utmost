# sibling 0LA1LB_1RC0LA_0LA0RD_1RB---, left frontier
SPEC='0LA1LB_1RC0LA_0LA0RD_1RB---'
def parse(s):
    T={}
    for q,part in enumerate(s.split('_')):
        for x in range(2):
            a=part[3*x:3*x+3]
            T[(q,x)]=None if a[2] in '-Z' else (int(a[0]),1 if a[1]=='R' else -1,ord(a[2])-65)
    return T
TT=parse(SPEC)
def frontier_next(q,w,fuel=10**6):
    """q at frontier (cell 0 blank, all left blank), w = cells 1..; run to next frontier visit.
    returns ('halt',steps) | ('front',q,w') with w' relative to new frontier | ('fuel',)"""
    tape={i+1:x for i,x in enumerate(w) if x}
    pos=0; st=q; lo=0  # lo: leftmost nonblank bound
    steps=0
    first=True
    while steps<fuel:
        x=tape.get(pos,0)
        a=TT[(st,x)]
        if a is None: return ('halt',steps)
        wr,d,nq=a
        if wr: tape[pos]=1
        else: tape.pop(pos,None)
        pos+=d; st=nq; steps+=1
        # frontier: head on blank and no nonblank at < pos ... and at pos
        if tape.get(pos,0)==0 and (not tape or min(tape)>pos):
            mx=max(tape) if tape else pos
            w2=[tape.get(i,0) for i in range(pos+1,mx+1)]
            return ('front',st,w2,steps,pos)
    return ('fuel',)
if __name__=='__main__':
    import random,sys
    random.seed(1)
    for _ in range(12):
        w=[random.randint(0,1) for _ in range(random.randint(3,12))]
        q=random.choice([1,3])
        r=frontier_next(q,w)
        print('BD'[q==3],''.join(map(str,w)),'->',r[0], r[1] if r[0]=='front' else '', ''.join(map(str,r[2])) if r[0]=='front' else r[1], r[3:] if r[0]=='front' else '')
