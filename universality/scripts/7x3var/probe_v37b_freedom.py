import sys, random
sys.path.insert(0,'.')
def gen(qs, groups, r, z0=0):
    out=[]; z=z0
    for a in groups:
        q=qs[r%len(qs)]; r+=1
        b=q-a
        if b<0: return None
        if b==0: z+=1; continue
        out.append(1+z); out.extend([0]*(b-1)); z=0
    return out, r, z
rng=random.Random(5)
for dist in ((0,1,2,2,3),(1,2,2,3),(0,1,1,2,2,2,3,3),(1,1,2,2,2,3)):
    tally={'halt':0,'long':0,'big':0,'empty':0}
    for t in range(500):
        P=rng.randint(2,12)
        qs=[rng.choice(dist) for _ in range(P)]
        groups=[rng.choice((0,0,1,2)) for _ in range(rng.randint(3,15))]
        r=0; z=0; res='long'
        for g in range(40):
            o=gen(qs,groups,r,z)
            if o is None: res='halt'; break
            groups,r,z=o
            if not groups: res='empty'; break
            if len(groups)>200000: res='big'; break
        tally[res]+=1
    print(dist, tally)
