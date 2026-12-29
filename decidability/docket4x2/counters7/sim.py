import sys
# T10 0LA1LB_0RC1RB_1LA0RD_0RB---
T = {(0,0):(0,-1,0),(0,1):(1,-1,1),(1,0):(0,1,2),(1,1):(1,1,1),(2,0):(1,-1,0),(2,1):(0,1,3),(3,0):(0,1,1),(3,1):None}
def show(tape,pos,q,lo,hi):
    s=''
    for i in range(lo,hi+1):
        c=str(tape.get(i,0))
        s+= ('['+c+']') if i==pos else c
    return 'ABCD'[q]+':'+s
def run(cells, q=0, pos=None, steps=400, every=1, frontier_only=False):
    tape={i:c for i,c in enumerate(cells)}
    if pos is None: pos=len(cells)-1
    top=max([i for i in tape if tape[i]]+[pos])
    for t in range(steps):
        a=T[(q,tape.get(pos,0))]
        lo=min([i for i in tape if tape[i]]+[pos]); hi=max([i for i in tape if tape[i]]+[pos])
        if not frontier_only and t%every==0: print(t,show(tape,pos,q,lo,hi))
        if a is None: print('HALT',t); return
        w,d,q2=a
        tape[pos]=w; pos+=d; q=q2
        if pos>top:
            top=pos
            if frontier_only: print(t,'FRONT',show(tape,pos,q,lo,hi+1))
if __name__=='__main__':
    pass
def parsecfg(s):
    q='ABCD'.index(s[0]); body=s[2:]; i=body.index('['); cells=[int(c) for c in body.replace('[','').replace(']','')]
    return q,cells,i
