# does beta/gamma respect the Fibonacci value (weights F_{i+2}, near cell least)? group inputs by value
import sys, itertools, collections
from m2v import V, strip
F=[1,2]
while len(F)<80: F.append(F[-1]+F[-2])
def Z(w): return sum(F[i] for i,c in enumerate(w) if c)
N=int(sys.argv[1]); off=int(sys.argv[2]) if len(sys.argv)>2 else 0
for q in 'BC':
    groups=collections.defaultdict(set); ex=collections.defaultdict(list)
    for n in range(1,N+1):
        for w in itertools.product((0,1),repeat=n):
            if not w[-1]: continue
            r,v=V(q,w)
            key=(r, Z(v) if v is not None else None)
            groups[Z(w)].add(key); ex[Z(w)].append((''.join(map(str,w)),key))
    bad=[z for z in groups if len(groups[z])>1]
    print(q,'values',len(groups),'non-functional',len(bad))
    for z in sorted(bad)[:4]: print('  ',z,ex[z][:6])
