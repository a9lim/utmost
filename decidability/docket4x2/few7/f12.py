# #12 0LB---_1LC0RD_1LB0LA_1LC1RB ; exempt B:.*01[0] (B on blank, blank right, p-1=1, p-2=0)
# word given nearest-first: w[0]=cell p-1 ... ; we mirror to put frontier on the right.
TR={(0,0):(0,-1,1),(1,0):(1,-1,2),(1,1):(0,1,3),(2,0):(1,-1,1),(2,1):(0,-1,0),(3,0):(1,-1,2),(3,1):(1,1,1)}
def run(w, maxsteps=10**6, OFF=300):
    # w nearest first; w[0] must be 1, w[1] must be 0
    n=len(w)
    tape=bytearray(2*OFF+n)
    base=OFF+n  # head position (frontier) index
    for i,c in enumerate(w): tape[base-1-i]=c
    p=base; q=1; hi=base
    visits=[(0,0,w_near(tape,base,OFF))]
    for t in range(maxsteps):
        x=tape[p]
        if t>0 and q==1 and x==0 and p>=hi and tape[p-1]==1 and tape[p-2]==0:
            g=w_near(tape,p,OFF); visits.append((t,p-base,g))
            if g[:2]==[1,2]: return visits,'glider',t
        a=TR.get((q,x))
        if a is None: return visits,'halt',t
        tape[p]=a[0]; p+=a[1]; q=a[2]
        if p>hi: hi=p
        if p<5: return visits,'left',t
        if p>=len(tape)-5: return visits,'right',t
    return visits,'run',maxsteps
def w_near(tape,p,OFF):
    # gap list nearest first: cells p-1, p-2, ... as 1 0^g1 1 0^g2 1 ...
    cells=[tape[i] for i in range(p-1,4,-1)]
    while cells and cells[-1]==0: cells.pop()
    ones=[i for i,c in enumerate(cells) if c]
    return [ones[i+1]-ones[i]-1 for i in range(len(ones)-1)]
if __name__=='__main__':
    import sys
    w=[int(c) for c in sys.argv[1]]
    v,r,t=run(w)
    for x in v: print(x)
    print(r,t)
