# #24 1LB---_0RC0LD_1RB0LA_0LC0RC
T = {('A',0):(1,-1,'B'), ('A',1):None, ('B',0):(0,1,'C'), ('B',1):(0,-1,'D'),
     ('C',0):(1,1,'B'), ('C',1):(0,-1,'A'), ('D',0):(0,-1,'C'), ('D',1):(0,1,'C')}
def show(tape,pos,q,lo,hi):
    return ''.join(('[%d]'%tape.get(i,0)) if i==pos else str(tape.get(i,0)) for i in range(lo,hi+1))
def is_visit(tape,pos,q):
    # C on blank, blanks to left, then 001000
    if q!='C' or tape.get(pos,0)!=0: return False
    if any(v and p<pos for p,v in tape.items()): return False
    return [tape.get(pos+i,0) for i in range(1,7)]==[0,0,1,0,0,0]
def closed(tape,pos,q):
    nz=[p for p,v in tape.items() if v]
    lo=min(nz+[pos]); hi=max(nz+[pos])
    x=tape.get(pos,0)
    right_blank = all(tape.get(p,0)==0 for p in range(pos+1,hi+1)) and x==0
    left_blank = all(tape.get(p,0)==0 for p in range(lo,pos))
    if q=='C' and right_blank: return True
    if q=='B' and right_blank: return True
    if q=='B' and x==0 and left_blank and tape.get(pos+1,0)==1: return True
    if q=='C' and x==1 and tape.get(pos-1,0)==0 and all(tape.get(p,0)==0 for p in range(lo,pos-1)): return True
    if q=='A' and x==0 and left_blank and tape.get(pos+1,0)==0: return True
    return False
def word_at(tape,pos):
    nz=[p for p,v in tape.items() if v]
    hi=max(nz+[pos])
    return ''.join(str(tape.get(p,0)) for p in range(pos,hi+1)).rstrip('0')
def run_visit(word, maxsteps=10**6, trace=None):
    """word read from head (head cell first). returns ('H'|'C'|'V'|'T', next word, steps, turns)"""
    tape={i:int(c) for i,c in enumerate(word) if c=='1'}
    pos=0;q='C';turns=[]
    lastdir=None
    for t in range(maxsteps):
        if t and is_visit(tape,pos,q): return ('V',word_at(tape,pos),t,turns,pos)
        if t and closed(tape,pos,q): return ('C',None,t,turns,pos)
        x=tape.get(pos,0); tr=T[(q,x)]
        if tr is None: return ('H',None,t,turns,pos)
        w,d,q2=tr
        if trace is not None: trace.append((t,q,pos,dict(tape)))
        if lastdir is not None and d!=lastdir: turns.append((t,q,pos,d))
        lastdir=d
        if w: tape[pos]=1
        else: tape.pop(pos,None)
        pos+=d;q=q2
    return ('T',None,maxsteps,turns,pos)
