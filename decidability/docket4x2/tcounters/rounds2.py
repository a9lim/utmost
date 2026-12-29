import sys
# instrumented version printing the tape at each turn and bounce
def run(q,w):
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
    def show(mark,pos,ch):
        L=max(last1()+2,pos+1)
        print('%-7s'%mark+''.join((ch if k==pos else ('1' if get(k) else '.')) for k in range(L)))
    pos=0; s=q
    while True:
        start=pos
        while True:
            if pos>last1(): show('ESC',pos,s); return
            c=get(pos)
            if s=='B' and c==0: s='C'; pos+=1; continue
            if s=='C' and c==0: setc(pos,1); s='B'; pos+=1; continue
            if s=='C' and c==1:
                if pos==start and start==0: setc(0,0); show('retC',0,'<'); return
                setc(pos-1,1); setc(pos,0); pos+=1; continue
            if s=='B' and c==1:
                nx=get(pos+1)
                if pos==start:
                    if nx==0: setc(pos+1,1); show('retB',0,'<'); return
                    setc(pos+1,0); setc(pos,0); dpos=pos-1
                else:
                    setc(pos-1,0); setc(pos,0); setc(pos+1,1-nx); dpos=pos-2
                show('turn',pos,'T')
                break
        while True:
            if dpos<0: show('retD',0,'<'); return
            c=get(dpos)
            if c==1: setc(dpos,0); dpos-=1; continue
            setc(dpos,1)
            if dpos-1<0: show('retA',0,'<'); return
            if get(dpos-1)==0: show('HALT',dpos,'H'); return
            if dpos-2<0: show('retB',0,'<'); return
            if get(dpos-2)==1:
                setc(dpos-2,0); setc(dpos-1,0); dpos=dpos-3; continue
            else:
                setc(dpos-2,1); setc(dpos-1,1); setc(dpos,0)
                show('bounce',dpos,'^')
                pos=dpos+1; s='C'; break
run(sys.argv[1],[int(c) for c in sys.argv[2]])
