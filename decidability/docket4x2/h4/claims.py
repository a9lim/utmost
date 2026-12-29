import itertools, sys
from ds import dstep
def phases_from(d, j=1, maxph=4):
    d=list(d)+[0]*300; z=0; out=[]
    while len(out)<maxph:
        d2,j2,k,c=dstep(d,j)
        if k=='Z': z+=1
        elif k=='H': out.append('H'); return out
        else: out.append(j2 and z+ (0) ) ; out[-1]=('S',j-1,c); z=0  # record L = J-1
        d,j=d2,j2
    return out
def S(L,c,Y): return [1]*(L-1)+[0,0]+[1]*(c+1)+list(Y)
res={}
for L in range(1,19,2):
  for c in range(1,16,2):
    outs=set()
    for n in range(0,13):
      for Y in itertools.product([0,1],repeat=n):
        d=S(L,c,Y)
        if sum(d)%2==0: continue
        if n>0 and Y[-1]==0: continue
        p=phases_from(d,1,2)
        outs.add(tuple(x if x=='H' else x[1] for x in p))
    res[(L,c)]=outs
for L in range(1,19,2):
  print('L=%d'%L)
  for c in range(1,16,2):
    print('   c=%d'%c, sorted(res[(L,c)], key=str))
