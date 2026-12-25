import sys,subprocess
from multiprocessing import Pool
side={}
for l in open('scratch/core.sweep.txt'):
    p=l.rstrip('\n').split('\t'); side[p[0]]=(p[1],p[2])
def chain(seq):
    c=0; best=0
    L=[x for x in seq]
    for a,b in zip(L,L[1:]):
        if a>=6 and b>=1.25*a: c+=1
    return c
def probe(spec):
    res=[]
    for refl,k in ((1,side[spec][0]),(0,side[spec][1])):
        if k!='NoCut': continue
        out=subprocess.run(['scratch/orbit',spec,str(refl),sys.argv[2],'6','29'],capture_output=True,text=True).stdout
        runs=0; c4=0; c8=0; mx=0; ends={}
        for line in out.splitlines():
            a,b,c=line.split('|')
            seq=[int(a.split()[1])]+[int(x.split(':')[1]) for x in b.split()]
            ch=chain(seq); runs+=1; mx=max(mx,ch); c4+=ch>=4; c8+=ch>=8
            e=c.split()[0]; ends[e]=ends.get(e,0)+1
        res.append('%s runs=%d max=%d c4=%d c8=%d %s'%('LR'[1-refl],runs,mx,c4,c8,','.join('%s=%d'%kv for kv in sorted(ends.items()))))
    return spec+'\t'+' ; '.join(res)
if __name__=='__main__':
    specs=[l.split()[0] for l in open(sys.argv[1])]
    with Pool(6) as pool:
        for r in pool.imap(probe,specs,chunksize=4): print(r,flush=True)
