import sys, random
from t13 import *
random.seed(int(sys.argv[1])); n=int(sys.argv[2]); span=int(sys.argv[3]); fuel=int(sys.argv[4])
res={'halt':0,'N':0,'none':0}; viol=0; maxent=0
for _ in range(n):
    m=rand_cfg(random.randint(1,span),random.choice([.3,.5,.7]))
    entered=False
    for k in range(fuel):
        if inN(m):
            if not entered: entered=True; maxent=max(maxent,m.steps)
            # closure check for a few steps
            m2=M(m.q,m.t,m.p)
            for j in range(30):
                if not m2.step(): viol+=1; break
                if not inN(m2): viol+=1; break
            break
        if not m.step(): break
    res['halt' if m.halted else ('N' if entered else 'none')]+=1
print(res,'closure violations',viol,'max entry step',maxent)
