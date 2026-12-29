# M2 right visit as a bouncer: right sweeps (B/C) and left sweeps (D), macro-stepped.
# config: tape list (cells 0..), returns sequence of events.
import sys
def visit_rounds(q, w, verbose=False):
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
    ev=[]
    # start: head at cell 0 in state q (B, C or D)
    pos=0; s=q
    if s=='D':
        # D visit: toggles cell 0
        if get(0)==0: setc(0,1); return 'A',t,ev
        setc(0,0); return 'D',t,ev
    while True:
        # right sweep from pos in state s (B or C); cells left of pos processed
        start=pos
        while True:
            if pos>last1():
                return 'E',t,ev
            c=get(pos)
            if s=='B' and c==0: s='C'; pos+=1; continue
            if s=='C' and c==0: setc(pos,1); s='B'; pos+=1; continue
            if s=='C' and c==1:
                # previous cell is 0 (B wrote 0), unless pos==start (C visit on 1: returns C)
                if pos==start and start==0:
                    setc(0,0); return 'C',t,ev
                if pos==start:
                    raise Exception('C on 1 at sweep start %d'%pos)
                setc(pos-1,1); setc(pos,0); pos+=1; continue
            if s=='B' and c==1:
                # turn: B at pos (1); previous cell pos-1 is 1 (C wrote)... unless pos==start
                nx=get(pos+1)
                if pos==start:
                    # B on 1 at sweep start: B1 -> D on next; returns into the cell left of pos
                    if nx==0:
                        setc(pos+1,1)
                        # A at pos (1) -> B at pos-1
                        if pos==0: return 'B',t,ev
                        raise Exception('B on 1 at inner sweep start')
                    else:
                        setc(pos+1,0); 
                        # D at pos (1) -> 0, D moves left from pos-1
                        setc(pos,0); dpos=pos-1
                        ev.append(('turn0',start,pos))
                else:
                    setc(pos-1,0); setc(pos,0); setc(pos+1,1-nx)
                    dpos=pos-2
                    ev.append(('turn',start,pos))
                break
        # left sweep: D at dpos moving left
        while True:
            if dpos<0: return 'D',t,ev
            c=get(dpos)
            if c==1: setc(dpos,0); dpos-=1; continue
            # c==0: write 1, A at dpos-1
            setc(dpos,1)
            if dpos-1<0: return 'A',t,ev
            if get(dpos-1)==0: return 'H',t,ev
            if dpos-2<0: return 'B',t,ev   # A1 -> 1LB at cell -1
            if get(dpos-2)==1:
                setc(dpos-2,0); setc(dpos-1,0); # dpos stays 1
                ev.append(('carry',dpos))
                dpos=dpos-3; continue
            else:
                setc(dpos-2,1); setc(dpos-1,1); setc(dpos,0)
                ev.append(('bounce',dpos))
                pos=dpos+1; s='C'; break
if __name__=='__main__':
    from m2v import V, strip
    import itertools
    bad=0
    for n in range(0,15):
        for w in itertools.product((0,1),repeat=n):
            for q in 'BCD':
                r,t,ev=visit_rounds(q,w)
                a=V(q,w)
                b=(r, strip(t) if r not in 'HE' else None)
                if a!=b:
                    bad+=1
                    if bad<5: print(q,w,a,b)
    print('bad',bad)
