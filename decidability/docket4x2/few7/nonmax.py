import random, sys, itertools
from collections import Counter
from hcell import runfull
OFF=200
def gl(tape,a,b):
    ones=[i for i in range(a,b+1) if tape[i]]
    if not ones: return ('none',)
    g=[ones[0]-a]+[ones[i+1]-ones[i]-1 for i in range(len(ones)-1)]
    return tuple(g)+('|',b-ones[-1])
C=Counter(); EX={}
def handle(w):
    s,r=runfull(w)
    # s[k]=(reach of pass k-1, tape at visit k, p_k)
    n=len(s)
    reach=[s[k+1][0]+OFF for k in range(n-1)]  # reach of pass k (returning)
    M=-1
    for k in range(n-1):
        t=reach[k]
        if k>=1 and t<=M:
            tape=s[k][1]; p=s[k][2]
            before=gl(tape,p+5,M)
            tape2=s[k+1][1]; p2=s[k+1][2]
            after=gl(tape2,p2+5,M)
            nxt = 'end' if k+1>=n-1 else ('NEWMAX' if reach[k+1]>M else 'stay')
            key=(before,after,nxt)
            C[key]+=1
            if key not in EX: EX[key]=''.join(map(str,w))
        M=max(M,t)
if __name__=="__main__":
  mode=sys.argv[1]
  if mode=='ex':
      for n in range(int(sys.argv[2])+1):
          for b in itertools.product([0,1],repeat=n): handle(list(b))
  else:
      random.seed(int(sys.argv[3]) if len(sys.argv)>3 else 1)
      for t in range(int(sys.argv[2])): handle([random.randint(0,1) for _ in range(int(mode))])
  for k,c in C.most_common(60): print(c,k[2],k[0],'->',k[1],EX[k])
  print(len(C))
