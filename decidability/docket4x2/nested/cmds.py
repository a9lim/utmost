# command words arriving at depth j (counted from the far end) for M1's left visits
import sys, itertools, collections
T={(0,0):None,(0,1):(1,1,1),(1,0):(1,-1,2),(1,1):(0,1,1),(2,0):(0,-1,1),(2,1):(0,1,3),(3,0):(1,1,0),(3,1):(0,1,3)}
S='ABCD'
def visit(q,w,watch):
    tape=list(w)+[0]*64; pos=0; arr=collections.defaultdict(list)
    arr[0].append(S[q])
    while True:
        if pos>=len(tape)-1: tape+=[0]*64
        a=T[(q,tape[pos])]
        if a is None: return 'H',arr
        wr,d,q2=a; tape[pos]=wr; pos+=d; q=q2
        if pos<0: return 'R',arr
        if d>0: arr[pos].append(S[q])
def swords(L):
    for bits in itertools.product((0,1),repeat=L-1):
        w=bits+(1,)
        if any(w[i]==0 and w[i+1]==0 for i in range(L-1)): continue
        yield w
L=int(sys.argv[1])
for k in (1,2,3,4,6):
    words=collections.Counter()
    for w in swords(L):
        for q in (0,3):
            r,arr=visit(q,w,None)
            words[''.join(arr[L-k])]+=1
    ws=sorted(words,key=lambda s:(len(s),s))
    print('depth L-%d: %d distinct, maxlen %d'%(k,len(ws),max(len(s) for s in ws)))
    print('   ',' '.join(ws[:60]))
