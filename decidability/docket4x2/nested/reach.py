# for left visits on words: compute result and deepest cell read
T={(0,0):None,(0,1):(1,-1,1),(1,0):(1,1,2),(1,1):(0,-1,1),(2,0):(0,1,1),(2,1):(0,-1,3),(3,0):(1,-1,0),(3,1):(0,-1,3)}
def visit(q,w,steps=10**6):
    tape=list(w)+[0]*8; pos=0; deep=0
    for _ in range(steps):
        if pos>=len(tape)-2: tape+=[0]*64
        a=T[(q,tape[pos])]
        if a is None: return None, deep
        w_,d,q2=a; tape[pos]=w_
        pos+= 1 if d==-1 else -1
        deep=max(deep,pos)
        q=q2
        if pos<0:
            ext=len(tape)
            while ext and tape[ext-1]==0: ext-=1
            return tape[:ext], deep
    raise Exception
