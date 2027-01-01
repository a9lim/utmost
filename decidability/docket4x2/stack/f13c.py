import sys
RAW={'z','p'}
RULES={('b','z'):['i'],('b','p'):['pphd'],('d','z'):['j'],('d','p'):['h'],
 ('h','z'):['zi','ppphdj'],('h','p'):['zpphd','ppphdh'],('i','z'):['u'],('i','p'):['z'],
 ('j','z'):['v'],('j','p'):[],('u','z'):[],('u','p'):['ppb'],('v','z'):[],('v','p'):['ppd']}
COST={'b':2,'j':2,'d':3,'h':1,'i':1,'v':1,'u':0,'z':-1,'p':-2}
def phi(s): return sum(COST[c] for c in s)
def cost(s): return phi(s)
def N(s,cap):
    # all Strip normal forms with phi<=cap; phi never decreases along Strip
    out=set(); work=[s]; seen=set()
    while work:
        s=work.pop()
        while s and s[0] in RAW: s=s[1:]
        if phi(s)>cap or len(s)>LCAP or s in seen: continue
        seen.add(s)
        i=-1
        for j in range(len(s)-2,-1,-1):
            if s[j] not in RAW and s[j+1] in RAW: i=j;break
        if i<0: out.add(s); continue
        for t in RULES[(s[i],s[i+1])]:
            work.append(s[:i]+t+s[i+2:])
    return out
Nmax=int(sys.argv[1]); C=int(sys.argv[2]); LCAP=int(sys.argv[3])
L={''}
for n in range(1,Nmax+1):
    cap=C+(Nmax-n)
    nl=set()
    for s in L:
        for a in ['zpphd','ppphdh']:
            nl|=N(s+a,cap)
    L=nl
    cs=sorted(cost(s) for s in L)
    mn=sorted(L,key=lambda s:(cost(s),len(s)))[:4]
    print(n,'cap',cap,'size',len(L),'mincosts',cs[:8],mn,flush=True)
