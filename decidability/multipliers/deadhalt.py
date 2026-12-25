import sys
def parse(spec):
    T={}
    for q,row in enumerate(spec.split('_')):
        for s in range(2):
            c=row[3*s:3*s+3]
            T[(q,s)]=None if c=='---' else (int(c[0]), 1 if c[1]=='R' else -1, ord(c[2])-65)
    return T
def dead2(T):
    """every halting pair (h,s): any arrival in h reads a symbol just written != s"""
    ins=[(k,v) for k,v in T.items() if v]
    for (h,s),v in T.items():
        if v is not None: continue
        for (p,a),(w,d,q) in ins:
            if q!=h: continue
            # arrival in h moving d; previous instruction entering p
            prevs=[(k2,v2) for k2,v2 in ins if v2[2]==p]
            if not prevs: continue   # p only a start state: h reads unknown only at step 1.. treat as dead after 1 step
            for (p2,a2),(w2,d2,_) in prevs:
                if d2==d: return False       # keeps direction: reads an unknown cell
                if w2==s: return False       # comes back onto a cell holding s
    return True
if __name__=='__main__':
    n=0;k=0
    out=open(sys.argv[2],'w') if len(sys.argv)>2 else None
    for l in open(sys.argv[1]):
        spec=l.split()[0]; n+=1
        if dead2(parse(spec)):
            k+=1
            if out: out.write(spec+'\n')
    print(n,k)
