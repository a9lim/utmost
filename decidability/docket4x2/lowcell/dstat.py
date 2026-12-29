# outcomes of runs from D at the left end reading 1 1 R (blank left): left end, glider, runner, halt
import random, sys, re
TR={(0,0):(0,-1,1),(1,0):(1,-1,2),(1,1):(0,1,3),(2,0):(1,-1,1),(2,1):(0,-1,0),(3,0):(1,-1,2),(3,1):(1,1,1)}
pats=[l.strip() for l in open(__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'..','few8','c12.txt')) if l.strip()]
comp=[]
for pt in pats:
    q,rest=pt.split(':'); l,r=rest.split('[');h,r=r.split(']')
    comp.append(('ABCD'.index(q),l,int(h),r))
def inA(tape,p,q,lo,hi):
    # left word in tape order from lo..p-1, right p+1..hi
    L=''.join(map(str,tape[lo:p])); R=''.join(map(str,tape[p+1:hi+1]))
    for (qq,l,h,r) in comp:
        if qq!=q or tape[p]!=h: continue
        # left: tape order, blanks beyond; pattern l in tape order (far..near)
        if l.startswith('.*'):
            if not re.fullmatch('0*'+'(.*)'+l[2:], L) and not re.fullmatch('.*'+l[2:], '0'*12+L): continue
        else:
            if not re.fullmatch('0*'+l, L): continue
        if r.endswith('.*'):
            if not re.fullmatch(r[:-2]+'.*', R): continue
        else:
            if not re.fullmatch(r+'0*', R): continue
        return True
    return False
random.seed(int(sys.argv[1])); L=int(sys.argv[2]); N=int(sys.argv[3])
from collections import Counter
C=Counter(); mx=0
for it in range(N):
    R=[1,1]+[random.randint(0,1) for _ in range(L)]
    PAD=8
    tape=[0]*PAD+R+[0]*(20*L+200); p=PAD; q=3; t=0
    res=None
    while t<10**6:
        lo=0; hi=max(i for i in range(len(tape)) if tape[i]) if any(tape) else p
        hi=max(hi,p)
        if inA(tape,p,q,0,hi): res='A'; break
        x=tape[p]; a=TR.get((q,x))
        if a is None: res='H'; break
        tape[p]=a[0]; p+=a[1]; q=a[2]; t+=1
        if p<1 or p>len(tape)-3: res='?edge'; break
    C[res]+=1; mx=max(mx,t)
print(C, 'max steps', mx)
