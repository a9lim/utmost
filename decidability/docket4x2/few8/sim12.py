# #12 0LB---_1LC0RD_1LB0LA_1LC1RB. States A=0,B=1,C=2,D=3.
TR={(0,0):(0,-1,1),(1,0):(1,-1,2),(1,1):(0,1,3),(2,0):(1,-1,1),(2,1):(0,-1,0),(3,0):(1,-1,2),(3,1):(1,1,1)}
def run(left, maxsteps=10**6, PAD=400):
    """left: cells in tape order (left to right) ending with ...0 1; head B on the blank right of it."""
    n=len(left)
    tape=bytearray(PAD)+bytearray(left)+bytearray(PAD)
    p=PAD+n; q=1
    lo=p
    out=[]  # (t, p, lo, snapshot of tape [lo0..p]) at each visit
    lo_all=p
    for t in range(maxsteps):
        x=tape[p]
        if q==1 and x==0 and tape[p-1]==1 and tape[p-2]==0 and not any(tape[p+1:p+50]):
            out.append((t,p,lo_all,bytes(tape)))
            if len(out)>1 and tape[p-3]==1 and tape[p-4]==0 and tape[p-5]==0 and tape[p-6]==1 and t>0:
                # glider (1,2,...) : closed
                return out,'glider',t
        a=TR.get((q,x))
        if a is None: return out,'halt',t
        tape[p]=a[0]; p+=a[1]; q=a[2]
        if p<lo_all: lo_all=p
        if p<5: return out,"left",t
        if p>len(tape)-60: return out,"right",t
    return out,'run',maxsteps
def fmt(tape,a,b):
    return ''.join(str(c) for c in tape[a:b])
