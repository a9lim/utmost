"""#5 two-stack: for each pass, the final stack (at the start of the walk that reaches the frontier),
drawn in absolute cells with the first frontier p0 = 0 marked."""
import sys
def passes(r, maxv=50):
    t=[]; w=[0]+[int(c) for c in r]; st='R'; s=None; p=0; out=[]; last=None
    while True:
        if st=='R':
            x=(w+[0,0,0,0])[:4]
            if all(c==0 for c in w): out.append(('closedR',)); return out
            if w[:2]==[0,1] and all(c==0 for c in w[2:]) and t and t[-1]=='S': out.append(('closedG',)); return out
            if x[1:]==[0,0,0]: t.append('S'); w=w[3:] or [0]; continue
            if x[1:]==[0,0,1]: t.append('M'); w=[0,0,0]+w[4:]; continue
            if x[1:3]==[0,1]: out.append(('halt',)); return out
            last=(list(t), 'A' if x[1:3]==[1,0] else 'B', list(w))
            if x[1:3]==[1,0]: st='L'; s='A'; w=[0,0,1]+w[3:]; continue
            st='L'; s='B'; w=[0,0,0]+w[3:]; continue
        if not t:
            if s=='B':
                out.append(('visit',p,last,''.join(map(str,w))))
                p-=1; st='R'; w=[0]+w
                if len(out)>maxv: return out
                continue
            out.append(('closedA',)); return out
        tok=t[-1]
        if s=='A' and tok=='S': last=None; t[-1]='M'; w=[0,0]+w; st='R'; continue
        t.pop()
        if tok=='S': w=[0,1,0]+w
        else: w=[0]+w; s='A' if s=='B' else 'B'
for r in sys.argv[1:]:
    for o in passes(r):
        if o[0]=='visit':
            p,last,nw=o[1],o[2],o[3]
            tt,tn,ww=last
            raw=''.join({'S':'S01','M':'M'}[x] for x in tt)
            # raw starts at cell p; mark cell 0
            line=''.join(raw[i] if i<len(raw) else ' ' for i in range(len(raw)))
            print(f"pass from {p:3d}: final stack {''.join(tt):20s} turn{tn}  raw@{p}: {raw}   |p0 at offset {-p}")
            print(f"            next word: {nw}")
        else: print(o)
    print()
