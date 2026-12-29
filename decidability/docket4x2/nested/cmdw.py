import sys, collections
T={(0,0):None,(0,1):(1,1,1),(1,0):(1,-1,2),(1,1):(0,1,1),(2,0):(0,-1,1),(2,1):(0,1,3),(3,0):(1,1,0),(3,1):(0,1,3)}
S='ABCD'
def visit(q,w):
    tape=list(w)+[0]*64; pos=0; arr=collections.defaultdict(str)
    arr[0]+=S[q]; init=list(tape)
    while True:
        a=T[(q,tape[pos])]
        if a is None: return 'H',arr,tape,init
        wr,d,q2=a; tape[pos]=wr; pos+=d; q=q2
        if pos<0: return 'R',arr,tape,init
        if d>0: arr[pos]+=S[q]
s=sys.argv[1]; q='ABCD'.index(sys.argv[2]) if len(sys.argv)>2 else 3
w=[int(c) for c in s[::-1]]
r,arr,tape,init=visit(q,w)
print(r)
for j in range(max(arr)+1):
    print('%3d  %d->%d  %s'%(j,init[j],tape[j],arr[j]))
