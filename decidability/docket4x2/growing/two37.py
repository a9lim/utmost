def run2(a,b,trace=False):
    v=0; tr=[]
    while True:
        if trace: tr.append((a,b))
        if b%3==1: return v,tr
        if b%3==2:
            k=(b-2)//3; a,b=a+2*k+3,k
        else:
            a,b=2,a+b
        v+=1
import sys
best=0
for m in range(0,200000):
    v,_=run2(0,m)
    if v>best: best=v; print(m,v, run2(0,m,True)[1][:40])
