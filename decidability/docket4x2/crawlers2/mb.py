# M_b: M with fresh cells (0) told apart from written blanks (2), counting fresh visits; after the
# (b+1)-th fresh visit it runs M (phase 2) and halts when M does; a halt in phase 1 loops forever.
# M_b halts from a start (phase 1, count 0, word over {1,2}) iff M has a halting run from the
# corresponding start with > b fresh visits.
import sys
from trace import parse
def L(i): return chr(65+i)
def build(spec,b):
    T=parse(spec)
    P2=4*(b+1); X=P2+4; m=X+1
    rows=[]
    def act(w,d,nq):
        return '%d%s%s'%(2 if w==0 else 1,'R' if d==1 else 'L',L(nq))
    for k in range(b+1):
        for q in range(4):
            row=''
            for s in (0,1,2):
                a=T[(q,0 if s!=1 else 1)]
                if a is None: row+='%dR%s'%(s,L(X)); continue
                w,d,nq=a
                if s==0: nxt=(k+1)*4+nq if k<b else P2+nq
                else: nxt=k*4+nq
                row+=act(w,d,nxt)
            rows.append(row)
    for q in range(4):
        row=''
        for s in (0,1,2):
            a=T[(q,0 if s!=1 else 1)]
            if a is None: row+='---'; continue
            w,d,nq=a; row+=act(w,d,P2+nq)
        rows.append(row)
    rows.append('0RX1RX2RX'.replace('X',L(X)))
    return '_'.join(rows)
if __name__=='__main__':
    print(build(sys.argv[1],int(sys.argv[2])))
