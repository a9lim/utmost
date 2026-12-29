# whole-machine simulator for M2, classification: H halt, E escape right (B/C with blanks to the right), F fuel
import sys, random
T={('A',0):None,('A',1):(1,-1,'B'),('B',0):(0,1,'C'),('B',1):(1,1,'D'),('C',0):(1,1,'B'),('C',1):(0,-1,'C'),('D',0):(1,-1,'A'),('D',1):(0,-1,'D')}
def run(q, tape, pos, fuel=10**6, trace=False):
    # tape dict
    t=dict(enumerate(tape)); steps=0; lo=min(t) if t else 0; hi=max(t) if t else 0
    rows=[]
    while steps<fuel:
        c=t.get(pos,0)
        if trace: rows.append((steps,q,pos,dict(t)))
        a=T[(q,c)]
        if a is None: return 'H',steps,rows
        wr,d,q=a; t[pos]=wr; pos+=d; steps+=1
        lo=min(lo,pos); hi=max(hi,pos)
        if q in 'BC' and all(v==0 for k,v in t.items() if k>=pos): return 'E',steps,rows
    return 'F',steps,rows
if __name__=='__main__':
    random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
    import collections
    cnt=collections.Counter(); mx=collections.defaultdict(int)
    for trial in range(20000):
        n=random.randint(1,24); tape=[random.randint(0,1) for _ in range(n)]
        pos=random.randrange(n); q=random.choice('ABCD')
        r,s,_=run(q,tape,pos,fuel=200000)
        cnt[r]+=1; mx[r]=max(mx[r],s)
        if r=='F' and cnt['F']<5: print('F',q,tape,pos)
    print(cnt, dict(mx))
