"""#5 as a two-stack system (few6 lane). Tokens S = 101, M = 1 on the left stack (bottom = frontier);
right word w as a list of bits, head cell first (always 0 in R). Rules:
R(t, 0000w) -> R(tS, 0w)       stride
R(t, 0001w) -> R(tM, 000w)     merge
R(t, 001w)  -> halt
R(t, 010w)  -> L(A, t, 001w)   turn A
R(t, 011w)  -> L(B, t, 000w)   turn B
L(B, tS, r) -> L(B, t, 010r) ; L(B, tM, r) -> L(A, t, 0r) ; L(A, tM, r) -> L(B, t, 0r)
L(A, tS, r) -> R(tM, 00r)      stop
L(B, -, r)  -> R(-, 0r)        visit (one cell further left)
L(A, -, r)  -> closed (A:[0].*)"""
import sys
def trim(w):
    while w and w[-1]==0: w.pop()
    return w
def run(r, maxmacro=10**6, trace=False):
    t=[]; w=[0]+[int(c) for c in r]; trim(w); st='R'; s=None
    visits=[''.join(map(str,w[1:]))]; n=0
    while n<maxmacro:
        n+=1
        if st=='R':
            x=(w+[0,0,0,0])[:4]
            if len(w)<=1 and all(v==0 for v in w): return 'closedR',visits,n
            if w==[0,1] and t and t[-1]=='S': return 'closedG',visits,n
            if x[1]==0 and x[2]==0 and x[3]==0:
                t.append('S'); w=w[3:]; 
                if not w: w=[0]
                continue
            if x[1]==0 and x[2]==0 and x[3]==1:
                t.append('M'); w=[0,0,0]+w[4:]; continue
            if x[1]==0 and x[2]==1: return 'halt',visits,n
            if x[1]==1 and x[2]==0: st='L'; s='A'; w=[0,0,1]+w[3:]; continue
            if x[1]==1 and x[2]==1: st='L'; s='B'; w=[0,0,0]+w[3:]; continue
        else:
            if not t:
                if s=='B':
                    st='R'; w=[0]+w; trim(w); visits.append(''.join(map(str,w[1:]))); 
                    if trace: print('visit',visits[-1])
                    continue
                return 'closedA',visits,n
            tok=t.pop()
            if s=='B' and tok=='S': w=[0,1,0]+w
            elif s=='B' and tok=='M': w=[0]+w; s='A'
            elif s=='A' and tok=='M': w=[0]+w; s='B'
            else: t.append('M'); w=[0,0]+w; st='R'
    return 'run',visits,n
if __name__=='__main__':
    for r in sys.argv[1:]:
        o,v,n=run(r); print(o,n); [print('  ',x) for x in v]
