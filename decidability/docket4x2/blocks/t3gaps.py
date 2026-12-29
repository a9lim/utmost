import sys
from t3macro import bounce, trim
def runs(l):
    # left list nearest first -> list of run lengths of 1s separated by 0s (nearest first), as string
    out=[]; c=0
    for x in l:
        if x==1: c+=1
        else: out.append(c); c=0
    out.append(c)
    return out
def gaps(w):
    # w starts with 1 (D cell); gaps between consecutive 1s, then 'inf'
    w=trim(w)
    if not w: return ['e']
    if w[0]!=1: return ['0start']
    g=[]; z=0
    for x in w[1:]:
        if x==1: g.append(z); z=0
        else: z+=1
    return g
if __name__=="__main__":
  l=[int(c) for c in sys.argv[1]][::-1]; w=[int(c) for c in sys.argv[2]]
  for k in range(int(sys.argv[3])):
      print(str(runs(trim(l))[::-1]).rjust(30), ''.join(map(str,gaps(w))))
      m=bounce(l,w)
      if m[0]=='halt': print('halt'); break
      _,l,w=m; l=trim(l); w=trim(w)
