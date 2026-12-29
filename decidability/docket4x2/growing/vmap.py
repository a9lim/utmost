#!/usr/bin/env python3
"""vmap.py MACHINE STATE SIDE WORD... (env CLOSED=AL,BL,... states closed on a blank past that end): from STATE at the end (SIDE=L: head on blank left of word; R: right of word),
run to the next visit (same state, head on blank beyond the same end, rest blank) and print the word then."""
import sys
def parse(m):
    T={}
    for q,row in enumerate(m.split('_')):
        for s in range(2):
            c=row[3*s:3*s+3]
            T[q,s]=None if c[0]=='-' else (int(c[0]),1 if c[1]=='R' else -1,ord(c[2])-65)
    return T
CLOSED_G={}
def nxt(T,q0,side,w,maxs=200000):
    tape={i:int(c) for i,c in enumerate(w)}
    pos=-1 if side=='L' else len(w); q=q0
    for n in range(1,maxs):
        a=T[q,tape.get(pos,0)]
        if a is None: return 'H',n
        wr,d,nq=a; tape[pos]=wr; pos+=d; q=nq
        if CLOSED_G and q in CLOSED_G and tape.get(pos,0)==0:
            nz=[k for k,v in tape.items() if v]
            if (CLOSED_G[q]=='R' and (not nz or pos>max(nz))) or (CLOSED_G[q]=='L' and (not nz or pos<min(nz))): return 'C',n
        if q==q0 and tape.get(pos,0)==0:
            nz=[k for k,v in tape.items() if v]
            if not nz: return ('',n)
            if (side=='L' and pos<min(nz)) or (side=='R' and pos>max(nz)):
                lo,hi=min(nz),max(nz)
                if side=='L': lo=pos+1
                else: hi=pos-1
                return ''.join(str(tape.get(k,0)) for k in range(lo,hi+1)),n
    return 'T',maxs
if __name__=='__main__':
    m,q,side=sys.argv[1],ord(sys.argv[2])-65,sys.argv[3]
    CLOSED={}
    import os
    for tok in os.environ.get('CLOSED','').split(','):
        if tok: CLOSED_G[ord(tok[0])-65]=tok[1]
    T=parse(m)
    for w in sys.argv[4:]:
        chain=[w]
        while True:
            r,n=nxt(T,q,side,chain[-1])
            chain.append('%s(%d)'%(r,n) if r in ('H','T','C') else r)
            if r in ('H','T','C') or len(chain)>12: break
        print(' -> '.join(chain))
