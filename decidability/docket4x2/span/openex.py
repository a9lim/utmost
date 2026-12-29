import sys, itertools
spec=sys.argv[1]; L=int(sys.argv[2]); F=int(sys.argv[3])
T={}
for q,row in enumerate(spec.split('_')):
    for s in range(2):
        c=row[3*s:3*s+3]; T[q,s]=None if c[0]=='-' else (int(c[0]),1 if c[1]=='R' else -1,ord(c[2])-65)
seen=0
for bits in itertools.product((0,1),repeat=L):
  for p in range(L):
    for q0 in range(4):
      tape=dict(enumerate(bits)); pos=p; q=q0; mn=mx=pos; halted=False; marks=[]
      for t in range(F):
        a=T[q,tape.get(pos,0)]
        if a is None: halted=True; break
        w,d,q=a; tape[pos]=w; pos+=d; mn=min(mn,pos); mx=max(mx,pos)
        if t+1 in (1000,10000,100000,F-1): marks.append((t+1,mn,mx))
      if not halted:
        print(chr(65+q0), bits, p, marks); seen+=1
        if seen>=4: sys.exit()
