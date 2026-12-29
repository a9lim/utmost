"""tseg.py: one segment of ---1LB_0RC1RD_1RB1RC_1LA0LD (#3 of 4x2-narrow.md) from D at the right frontier, left word nearest first; ends at a halt, past the frontier in B or C (closed), or in D (a return, with the new word)."""
tm={('A',1):(1,-1,'B'),('B',0):(0,1,'C'),('B',1):(1,1,'D'),('C',0):(1,1,'B'),('C',1):(1,1,'C'),('D',0):(1,-1,'A'),('D',1):(0,-1,'D')}
def seg(w):
    t={-(i+1):b for i,b in enumerate(w)}; p=0; q='D'; F=0; s=0
    while True:
        v=t.get(p,0)
        if (q,v) not in tm: return 'H',None,s
        a,d,q=tm[q,v]; t[p]=a; p+=d; s+=1
        if p>F:
            if q in 'BC': return 'C',None,s
            nw=[t.get(p-1-i,0) for i in range(p-1-min(t)+1)]
            while nw and nw[-1]==0: nw.pop()
            return 'V',nw,s
def chain(w):
    out=[''.join(map(str,w))]
    for k in range(50):
        o,nw,s=seg(w)
        out.append('%s(%d)'%(o,s))
        if o!='V': break
        w=nw; out.append(''.join(map(str,w)))
    return out
