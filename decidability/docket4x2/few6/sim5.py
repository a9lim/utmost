"""#5 1LA0LB_1RC0LA_0RD1RA_1RB---: visit chains from B:[0].* (few6 lane)."""
import sys, random
M='1LA0LB_1RC0LA_0RD1RA_1RB---'
def parse(m):
    tm={}
    for q,p in enumerate(m.split('_')):
        for x in range(2):
            t=p[3*x:3*x+3]
            tm[q,x]=None if t[0]=='-' else (int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
    return tm
TM=parse(M)
def run_visit(tape,pos,maxsteps=20000):
    """tape: dict; B at pos on 0 with all blank left. run until next visit / halt / closed."""
    q=1; t=0
    lo=pos
    hi=max([k for k,v in tape.items() if v]+[pos])
    while t<maxsteps:
        x=tape.get(pos,0)
        a=TM[q,x]
        if a is None: return 'halt',tape,pos,t
        w,d,nq=a
        tape[pos]=w; pos+=d; q=nq; t+=1
        if pos<lo:
            # head left of all previous cells: all blank to its left
            if q==1: return 'visit',tape,pos,t
            if q==0: return 'A',tape,pos,t
        lo=min(lo,pos)
        if pos>hi:
            hi=pos
            if q==1 and tape.get(pos,0)==0 and not any(tape.get(k,0) for k in range(pos+1,pos+3)) and all(v==0 for k,v in tape.items() if k>pos):
                return 'Bright',tape,pos,t
    return 'run',tape,pos,t
def word(tape,lo,hi):
    return ''.join(str(tape.get(k,0)) for k in range(lo,hi+1))
def chain(r,maxv=100,verbose=True):
    tape={i+1:int(c) for i,c in enumerate(r)}
    pos=0; out=[]
    hi=len(r)
    for v in range(maxv):
        if verbose: print(f"visit {v} at {pos}: {word(tape,pos+1,hi)}")
        o,tape,pos2,t=run_visit(tape,pos)
        if verbose: print(f"   -> {o} after {t} steps at {pos2}")
        out.append((o,t))
        if o!='visit': break
        hi=max([k for k,v in tape.items() if v]+[pos2])
        pos=pos2
    return out
if __name__=='__main__':
    chain(sys.argv[1])
