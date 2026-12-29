# print the tape at each growth event (D on the blank beyond the last 1) during a visit
import sys
T={('A',0):None,('A',1):(1,-1,'B'),('B',0):(0,1,'C'),('B',1):(1,1,'D'),('C',0):(1,1,'B'),('C',1):(0,-1,'C'),('D',0):(1,-1,'A'),('D',1):(0,-1,'D')}
def run(q,w):
    tape=list(w)+[0]*200; pos=0; L=len(w)-1; ev=[]
    while pos>=0:
        c=tape[pos]
        if q=='D' and pos>L and c==0:
            ev.append((pos,''.join('1' if x else '.' for x in tape[:pos])))
        a=T[(q,c)]
        if a is None: return 'H',ev
        wr,d,q=a; tape[pos]=wr
        if wr and pos>L: L=pos
        pos+=d
        if q in 'BC' and all(x==0 for x in tape[pos:]): return 'E',ev
    return q,ev
w=[int(c) for c in sys.argv[2]]
r,ev=run(sys.argv[1],w)
print('L0=',len(w)-1)
for p,s in ev: print('%3d'%p,s)
print(r)
