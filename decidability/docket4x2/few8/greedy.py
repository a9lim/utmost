# Narrow #12's exemption: exempt set = list of near-words P (pattern B:.*P[0]), refines = all
# words tried so far. Grow each P to its children 0P, 1P; keep a child out if the rest ranks.
import subprocess, sys, time
import os
U=os.environ.get('UTMOST', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'target', 'release', 'utmost')); M='0LB---_1LC0RD_1LB0LA_1LC1RB'
def ranks(ex, refs, limit=60):
    cmd=[U,'rank',M,'--sweep','--closed','@c12.txt','--time-limit',str(limit)]
    for p in ex: cmd+=['--exempt','B:.*%s[0]'%p]
    for r in sorted(refs): cmd+=['--refine','B:.*%s[0]'%r]
    t=time.time(); out=subprocess.run(cmd,capture_output=True,text=True)
    ok='rank found and checked' in out.stdout+out.stderr
    return ok, time.time()-t
ex=sys.argv[1].split(','); refs=set(sys.argv[2].split(',')) if len(sys.argv)>2 and sys.argv[2] else set()
maxlen=int(sys.argv[3]) if len(sys.argv)>3 else 14
refs|=set(ex)
print('start', ranks(ex,refs)); sys.stdout.flush()
changed=True
while changed:
    changed=False
    for P in list(ex):
        if len(P)>=maxlen: continue
        kids=['0'+P,'1'+P]
        trial_refs=refs|set(kids)
        rest=[e for e in ex if e!=P]
        for keep in ([],[kids[0]],[kids[1]],kids):
            ok,dt=ranks(rest+keep, trial_refs)
            print('  try', P, '->', keep, ok, '%.1fs'%dt); sys.stdout.flush()
            if ok:
                if keep!=[P] :
                    ex=rest+keep; refs=trial_refs; changed=True
                break
        if changed: break
    print('EX', sorted(ex, key=lambda s:(len(s),s))); sys.stdout.flush()
