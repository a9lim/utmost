import re, itertools, sys
from mtrace import mstep
def rl(s): return ' '.join(('a' if m[0]=='1' else 'z')+str(len(m)) for m in re.findall(r'1+|0+',s))
def epoch(D,maxn=10**6):
    # config: cell -1 = 1 (leftmost), cell 0 = 0 (C here), cells 1.. = D
    c={-1:1,0:0}
    for i,ch in enumerate(D): c[1+i]=int(ch)
    mode='C'; p=0; rounds=0
    for n in range(maxn):
        o=[i for i in c if c[i]]
        if mode=='C' and all(c.get(i,0)==0 for i in range(p,max(o)+1)): return 'escR',rounds,None
        if mode=='A' and all(c.get(i,0)==0 for i in range(min(o),p+1)): return 'escL',rounds,None
        r,mode,p=mstep(c,mode,p)
        if r=='A2': return 'halt',rounds,None
        if r=='A4':
            rounds+=1
            o2=[i for i in c if c[i]]
            if min(o2)<-1:
                # new epoch start: leftmost at -2, C at -1
                Dn=''.join(str(c.get(i,0)) for i in range(0,max(o2)+1))
                return 'ext',rounds,Dn
    return 'run',rounds,None
if __name__=='__main__':
    for D in sys.argv[1:]:
        r=epoch(D); print(rl(D),'=>',r[0],r[1],rl(r[2]) if r[2] else '')
