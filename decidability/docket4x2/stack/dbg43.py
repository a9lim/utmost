import sys
sys.setrecursionlimit(10000)
import eg43
orig=eg43.T.__wrapped__
stack=[]
def T(l,s):
    stack.append((l,' '.join(s)))
    if len(stack)>60:
        for x in stack[:60]: print(x)
        raise SystemExit
    r=orig(l,s); stack.pop(); return r
eg43.T=T
W2=''.join(map(str,[0,0,1,1,1,0,1,0,1,1,0,1,0,0,0,0,1,0,1,0,1,1,1,0,0,0,1,0,0,1,1,0,0,0,1,1,1,0,1,0,0,0,0,0,0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,1,0,1,1,0,0,1,0,0,1,1,1,1,0,0,1,1,0,0,0,1,1,0,0,1,0,0,1,1,1,0,0,0,0,1,1]))
states=[('R',)]
for i,l in enumerate(W2):
    new=[]
    for s in states: new.extend(T(l,s))
    states=list(dict.fromkeys(new))
    print(i+1,len(states),max(len(s) for s in states) if states else 0)
    if not states: break
