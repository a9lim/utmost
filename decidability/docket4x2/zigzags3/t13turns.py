import sys, random
from t13 import *
def tape_str(m, lo, hi):
    return ''.join(('[' if i==m.p else '')+str(m.t.get(i,0))+(']' if i==m.p else '') for i in range(lo,hi+1))
def run(m, nturns, lo, hi, show_left=True):
    # print at every turn: B0 (right turn: B reads 0 in right sweep) and C0/LB0 (left turns)
    prevdir=None; k=0
    while k<nturns:
        q=m.q; h=m.t.get(m.p,0)
        if inN(m): print('N at', m.steps, tape_str(m,lo,hi)); return
        a=T[(q,h)]
        if a is None: print('HALT', m.steps, tape_str(m,lo,hi)); return
        d=a[1]
        # a turn = direction change of the macro sweep; detect: R1 = B reading 0 after D wrote (moving right)
        if q==1 and h==0 and prevdir==1:
            print(f'{m.steps:6d} R ', tape_str(m,lo,hi)); k+=1
        if q==3 and h==0 and prevdir==-1 and show_left:
            print(f'{m.steps:6d} L ', tape_str(m,lo,hi)); k+=1
        prevdir=d
        m.step()
random.seed(int(sys.argv[1]))
g=[random.randint(0,1) for _ in range(int(sys.argv[2]))]
k=int(sys.argv[3])
t={}
for i in range(2*k): t[i]= (i+1)%2   # (10)^k
for i,c in enumerate(g): t[2*k+i]=c
m=M(3,t,-1)   # D on blank left of the bouncer
run(m,int(sys.argv[4]),-12,2*k+len(g)+8)
