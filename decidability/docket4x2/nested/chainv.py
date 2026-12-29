# For a D visit: list the chain of visits leading to the deepest point reached last (the 'spine' at the time of the last growth)
import sys
T={(0,0):None,(0,1):(1,-1,1),(1,0):(1,1,2),(1,1):(0,-1,1),(2,0):(0,1,1),(2,1):(0,-1,3),(3,0):(1,-1,0),(3,1):(0,-1,3)}
S='ABCD'
def run(q,w):
    tape=list(w)+[0]*80; pos=0; stack=[(0,S[q],''.join(map(str,w)))]; best=None
    ext=len(w)
    while True:
        if pos>=len(tape)-2: tape+=[0]*80
        a=T[(q,tape[pos])]
        if a is None: return best,'H'
        w_,d,q2=a
        if pos>=ext and w_==1:
            ext=pos+1; best=list(stack)
        tape[pos]=w_
        npos=pos+(1 if d==-1 else -1)
        if npos>pos:
            e=len(tape)
            while e and tape[e-1]==0: e-=1
            stack.append((npos,S[q2],''.join(map(str,tape[npos:e]))))
        else:
            stack.pop()
        if npos<0: return best,'R'
        pos=npos; q=q2
s=sys.argv[1]
w=[int(c) for c in s[::-1]]
best,res=run(3,w)
print(res)
for d,q,u in best: print('%3d %s %s'%(d,q,u))
