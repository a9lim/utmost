"""U20 with state E removed: what the two natural redefinitions of C/b do on the paper's fixture."""
import sys
from tm import TM, Run
BASE = """
A: g>bLA b>gLA X>cRB c>XLA d>bLA
B: g>gRA b>gRB X>cRB c>bLC d>-
C: g>bLC b>{cb} X>XRC c>XLC d>bLD
D: g>gRB b>gRD X>cRD c>XLC d>-
"""
def F(k): return 'X' + 'dg'*(k+1)
def slot(w, ks): return 'X'*(w-len(ks)) + ''.join(F(k) for k in reversed(ks))
def bank(slots): return 'dd' + ''.join(slot(w,ks) for w,ks in reversed(slots)) + 'X'
slots=[(2,[]),(2,[2]),(4,[2,9])]
P=bank(slots); data='bXbXbbbX'
def queue(r, lo):
    hi=max(k for k,v in r.tape.items() if v!='c')
    return ''.join(r.get(i) for i in range(lo,hi+1))
for name,cb in [('C/b=dRB','dRB'),('C/b=gRA','gRA')]:
    T=TM.parse("ABCD","gbXcd",BASE.format(cb=cb),'c')
    r=Run(T,list(P+data),len(P),'A')
    print(name, 'instructions', T.count())
    seen=0
    for _ in range(400000):
        key=(r.state,r.get(r.head))
        if not r.step():
            print('  HALT at',key,'step',r.steps); break
        if key==('C','b'):
            seen+=1
            if seen<=6: print('  C/b fired at step',r.steps,'head',r.head-len(P),'tape right of program:',queue(r,len(P)))
    else:
        print('  no halt in 400000 steps; C/b fired',seen,'times; head',r.head-len(P),'queue length',len(queue(r,len(P))))
