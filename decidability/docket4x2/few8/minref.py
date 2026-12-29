import subprocess,sys
import os
U=os.environ.get('UTMOST', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'target', 'release', 'utmost')); M='0LB---_1LC0RD_1LB0LA_1LC1RB'
E=sys.argv[1]; refs=sys.argv[2].split(',')
def ok(rs):
    cmd=[U,'rank',M,'--sweep','--closed','@c12.txt','--exempt',E,'--time-limit','60']
    for r in rs: cmd+=['--refine','B:.*%s[0]'%r]
    o=subprocess.run(cmd,capture_output=True,text=True)
    return 'rank found and checked' in o.stdout+o.stderr
assert ok(refs)
i=0
while i<len(refs):
    t=refs[:i]+refs[i+1:]
    if ok(t): refs=t
    else: i+=1
print(','.join(refs))
