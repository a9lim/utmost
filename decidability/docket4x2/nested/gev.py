# record tape snapshots at growth events (B writes 1 at the frontier) during a D visit
import sys, random
T={(0,0):None,(0,1):(1,-1,1),(1,0):(1,1,2),(1,1):(0,-1,1),(2,0):(0,1,1),(2,1):(0,-1,3),(3,0):(1,-1,0),(3,1):(0,-1,3)}
def growth_events(q,w):
    tape=list(w)+[0]*80; pos=0; ev=[]; ext=len(w)
    while True:
        if pos>=len(tape)-2: tape+=[0]*80
        a=T[(q,tape[pos])]
        if a is None: return ev,'H',tape
        w_,d,q2=a
        if pos>=ext and w_==1:
            ev.append((pos,''.join(map(str,tape[:ext]))))
            ext=pos+1
        tape[pos]=w_
        npos=pos+(1 if d==-1 else -1)
        if npos<0: return ev,'R',tape[:ext]
        pos=npos; q=q2
if __name__=='__main__':
    s=sys.argv[1]
    w=[int(c) for c in s[::-1]]
    ev,res,t=growth_events(3,w)
    print(res)
    for p,snap in ev: print(p, snap[::-1])
    print(''.join(map(str,t))[::-1])
