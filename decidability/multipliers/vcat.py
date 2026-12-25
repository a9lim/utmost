import sys
sys.path.insert(0,'scratch')
from vmap import table
from fractions import Fraction as Fr
from multiprocessing import Pool
def cat(line):
    p=line.rstrip('\n').split('\t'); spec=p[0]
    out=[]; cats=[]
    for reflect,side,k in ((True,'L',p[1]),(False,'R',p[2])):
        if k!='NoCut': continue
        try: types,rules=table(spec,reflect,N=36,cap=40000)
        except Exception as e: cats.append('err'); continue
        c='S1'; desc=[]
        for (q,x,u,y),f in sorted(rules.items()):
            if f is None: c='nofit' if c in('S1','INT') else c; continue
            M,o=f
            sl=[]; nb=0
            for e in o:
                if e[1]=='b':
                    nb+=1; s=e[6]*len(e[4])/len(u); sl.append(s)
            if all(s==1 for s in sl): continue
            rat=any(s.denominator>1 for s in sl)
            d='%s%s:[%s|%s^n|%s]m%d '%(side,'ABCD'[q],x,u,y,M)+' '.join(('%d:%s'%(e[0],e[1][0])) if e[1]!='b' else '%d:%s[%s|%s|%s]%sn%+s'%(e[0],'ABCD'[e[2]],e[3],e[4],e[5],e[6],e[7]) for e in o)
            desc.append(d)
            if rat:
                c='RAT%d'%max(nb, int(c[3:]) if c.startswith('RAT') else 0)
            elif not c.startswith('RAT') and c!='nofit': c='INT'
        cats.append(c); out+=desc
    return spec+'\t'+'/'.join(cats)+'\t'+' || '.join(out)
if __name__=='__main__':
    lines=open(sys.argv[1]).readlines()
    with Pool(6) as pool:
        for r in pool.imap(cat,lines,chunksize=8): print(r)
