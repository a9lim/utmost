# fast #11 simulator. tape as bytearray with offset. returns list of visits (t, p, gaps) and outcome
W={(0,1):(0,-1,1),(1,0):(1,1,2),(1,1):(0,-1,3),(2,0):(1,1,1),(2,1):(0,1,2),(3,0):(0,-1,2),(3,1):(1,-1,0)}
PRE=[0,0,0,0,1,0,0]
def gaps_at(tape,p,hi):
    ones=[k for k in range(p+4,hi) if tape[k]]
    return [ones[i+1]-ones[i]-1 for i in range(len(ones)-1)]
def run(word, maxsteps=10**6, OFF=200):
    cells=PRE+list(word)
    n=len(cells)
    tape=bytearray(OFF+n+OFF)
    for i,c in enumerate(cells): tape[OFF+i]=c
    q=2; p=OFF; lo=OFF  # lo: leftmost cell ever nonblank bound
    visits=[(0,0,gaps_at(tape,OFF,OFF+n),0)]
    reach=0
    for t in range(maxsteps):
        x=tape[p]
        if t>0 and q==2 and x==0 and p<=lo and tape[p+1]==0 and tape[p+2]==0 and tape[p+3]==0 and tape[p+4]==1 and tape[p+5]==0 and tape[p+6]==0:
            visits.append((t,p-OFF,gaps_at(tape,p,OFF+n+3),reach-OFF)); reach=p
        a=W.get((q,x))
        if a is None: return visits,'halt',t
        tape[p]=a[0]; p+=a[1]; q=a[2]
        if p>reach: reach=p
        if p<lo:
            lo=p
            if p<5: return visits,'left',t
        if p>=OFF+n+2: return visits,'esc',t
        # left cycler detection: head far left of any 1? (D:1[1]0 pattern) -> treat as closed when lo moves past f-12
    return visits,'run',maxsteps
if __name__=='__main__':
    import sys
    w=[int(c) for c in sys.argv[1]]
    v,r,t=run(w)
    for x in v: print(x)
    print(r,t)
