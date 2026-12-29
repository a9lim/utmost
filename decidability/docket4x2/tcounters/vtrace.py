import sys
T={('A',0):None,('A',1):(1,-1,'B'),('B',0):(0,1,'C'),('B',1):(1,1,'D'),('C',0):(1,1,'B'),('C',1):(0,-1,'C'),('D',0):(1,-1,'A'),('D',1):(0,-1,'D')}
def trace(q,w,show=True,width=None):
    tape=[0]+list(w)+[0]*40; pos=1; steps=0; rows=[]
    while pos>=1:
        c=tape[pos]
        rows.append((q,pos,list(tape)))
        a=T[(q,c)]
        if a is None: return 'H',rows
        wr,d,q=a; tape[pos]=wr; pos+=d; steps+=1
        if pos>=len(tape)-1: tape+=[0]*40
        if steps>100000: return 'F',rows
    rows.append((q,pos,list(tape)))
    return q,rows
if __name__=='__main__':
    q=sys.argv[1]; w=[int(c) for c in sys.argv[2]]
    r,rows=trace(q,w)
    W=max(max(i for i,v in enumerate(t) if v) if any(t) else 0 for _,_,t in rows)+3
    W=max(W,max(p for _,p,_ in rows)+2)
    only=len(sys.argv)>3
    prev=None
    for i,(q,p,t) in enumerate(rows):
        s=''.join((q if t[k] else q.lower()) if k==p else ('1' if t[k] else '.') for k in range(W))
        print('%5d %s'%(i,s))
    print('returns',r)
