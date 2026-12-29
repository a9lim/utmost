"""One left-end visit of #34 on a run list: next run list, and how far right it touched (absolute)."""
import sys
from vis import *
def visit(rs,m=M34):
    w=word(rs)
    r=nextvisit(w,m)
    if r[0]!='V': return r[0],None
    w2=r[1]
    # output cell j sits at input cell j-2
    n=max(len(w),len(w2)-2)+2
    a=w.ljust(n,'0'); b=w2[2:].ljust(n,'0')
    # rightmost differing input cell
    d=max([i for i in range(n) if a[i]!=b[i]],default=-1)
    # count input runs fully left of d+1
    return runs(w2), d
if __name__=='__main__':
    for rs in eval(sys.argv[1]):
        out,d=visit(rs); w=word(rs)
        if d is None: print(rs,'->',out); continue
        print(rs,'->',out,' touched to cell',d,'of',len(w), '| input prefix touched:',w[:d+1])
