import random, sys
from collections import Counter
from wlemma import onepass
P=int(sys.argv[1]); T=int(sys.argv[2]); maxlen=int(sys.argv[3])
random.seed(7)
start=[(0,'....#..'+''.join(x)) for x in __import__('itertools').product('.#',repeat=P-7)]
seen=set(); todo=[]
for s in start: seen.add(s); todo.append(s)
noreach=[]
edges=Counter()
while todo:
    f,w=todo.pop(0)
    for t in range(T):
        n=random.randint(0,maxlen)
        rest=[random.randint(0,1) for _ in range(n)]
        cells=[1 if c=='#' else 0 for c in w]+rest
        r=onepass(cells,f,P)
        if r[0]=='V':
            key=(r[1],r[2])
            edges[((f,w),key)]+=1
            if r[3]<P and f<0: noreach.append(((f,w),key,''.join(map(str,rest))))
            if key not in seen: seen.add(key); todo.append(key)
    if len(seen)>int(sys.argv[4]): print('too many'); break
print('windows',len(seen),'noreach',len(noreach))
for x in noreach[:10]: print('  NR',x)
for f,w in sorted(seen,key=lambda x:(-x[0],x[1])): print(f,w)
