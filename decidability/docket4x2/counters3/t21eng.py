"""T21: the left parts and the right half's shape at the B turns of long-lived random starts."""
import random, sys, re
sys.path.insert(0,'counters3'); import audit
T=audit.parse('1LB---_0RC0LD_0RD1RC_1LA0LB')
rng=random.Random(int(sys.argv[1]))
from collections import Counter
eng=Counter(); ex={}
for it in range(int(sys.argv[2])):
    span=rng.randint(4,30); cells=[rng.randint(0,1) for _ in range(span)]
    q=rng.randrange(4); pos=rng.randrange(span)
    tape=bytearray(4096)+bytearray(cells)+bytearray(4096); p=4096+pos
    halted=False
    for t in range(300000):
        a=T[q,tape[p]]
        if a is None: halted=True; break
        w,d,q2=a; tape[p]=w; p+=d; q=q2
    if halted: continue
    # run on and record the configurations at B on 0 moving right (turns)
    seen=Counter()
    for t in range(20000):
        a=T[q,tape[p]]
        if a is None: break
        if q==1 and tape[p]==0:
            lo=p
            while tape[lo-1] or tape[lo-2] or tape[lo-3]: lo-=1
            left=''.join('01'[x] for x in tape[max(lo,p-12):p])
            right=''.join('01'[x] for x in tape[p+1:p+13])
            seen[left]+=1
        w,d,q2=a; tape[p]=w; p+=d; q=q2
    for k,v in seen.most_common(2): eng[k]+=1; ex.setdefault(k, audit.show(q,tape,p))
for k,v in eng.most_common(30): print(v, repr(k), ex[k][:100])
