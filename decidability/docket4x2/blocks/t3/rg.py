# T3 interior bounce on (rho, gam), from decidability/docket4x2/blocks/t3rg.py, standalone.
def bounce(rho, gam):
    i=0
    while i<len(gam) and gam[i]!=0: i+=1
    tau=gam[:i]; wall=i<len(gam); rest=gam[i+1:] if wall else None
    runs=[(rho[0] if rho else 0)+2]
    for z in tau:
        if z==1: runs[-1]+=2
        else: runs.append(2)
    left=runs[::-1]+list(rho[1:])
    resid=rest if wall else [1]
    outs=[]; j=0; c=left[0]
    while True:
        outs.append([2]*(c//3)); k=c%3
        if k==0: return (left[j+1:], [g for o in outs[::-1] for g in o]+resid)
        nxt=left[j+1] if j+1<len(left) else 0
        if k==1:
            outs[-1]=[1]+outs[-1]
            if j+1>=len(left): return ([], [g for o in outs[::-1] for g in o]+resid)
            j+=1; c=nxt
        else:
            outs[-1]=[0,2]+outs[-1]
            if nxt==0: return None
            j+=1; c=nxt-1
def clean(rho,gam):
    return not rho and len(gam)%2==1 and gam==[1,2]*(len(gam)//2)+[1]
def orbit(rho,gam,maxb=1000):
    out=[(list(rho),list(gam))]
    while not clean(rho,gam) and len(out)<maxb:
        r=bounce(rho,gam)
        if r is None: out.append('halt'); break
        rho,gam=r; out.append((rho,gam))
    return out
def fmt(s):
    if s=='halt': return 'halt'
    rho,gam=s
    return ('.'.join(map(str,rho[::-1]))).rjust(30)+' | '+''.join(map(str,gam))
if __name__=='__main__':
    import sys
    rho=[int(x) for x in sys.argv[1].split('.') if x][::-1] if sys.argv[1]!='-' else []
    gam=[int(c) for c in sys.argv[2]] if sys.argv[2]!='-' else []
    for s in orbit(rho,gam): print(fmt(s))
