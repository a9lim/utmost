"""pot00.py SPEC L CAP: f = number of 00 pairs between the outermost 1s. Over every start of L cells, the
largest rise of f in one step and over a run, and f's change at each B-frontier visit (B on a blank beyond the
support), and the same of f between consecutive B-frontier visits."""
import sys, itertools
from collections import Counter
from sim import parse
spec=sys.argv[1]; L=int(sys.argv[2]); cap=int(sys.argv[3]); tm=parse(spec)
def f(tape):
    ones=[p for p,v in tape.items() if v]
    if not ones: return 0
    a,b=min(ones),max(ones)
    return sum(1 for p in range(a,b) if tape.get(p,0)==0 and tape.get(p+1,0)==0)
step_rise=Counter(); visit_delta=Counter(); between=Counter(); runrise=0
for bits in itertools.product((0,1),repeat=L):
    for h in range(L):
        for q in range(4):
            tape={i:b for i,b in enumerate(bits)}; pos=h; qq=q
            fv=f(tape); lastvisit_f=None; fmax=fv
            for t in range(cap):
                x=tape.get(pos,0); ones=[p for p,v in tape.items() if v]
                vis = qq==1 and x==0 and (not ones or pos>max(ones) or pos<min(ones))
                if vis:
                    if lastvisit_f is not None: between[min(fv-lastvisit_f,3)]+=1
                    lastvisit_f=fv
                tr=tm[qq,x]
                if tr is None: break
                w,d,q2=tr; tape[pos]=w; pos+=d; qq=q2
                f2=f(tape)
                if f2>fv: step_rise[f2-fv]+=1
                if vis: visit_delta[f2-fv]+=1
                fv=f2
print('rises of f in one step:',sorted(step_rise.items()))
print('change of f at a B-frontier step:',sorted(visit_delta.items()))
print('change of f between consecutive B-frontier visits (capped at 3):',sorted(between.items()))
