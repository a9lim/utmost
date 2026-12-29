from fm import *
TT=[0,0,1,0,0]; GG=[0,0]+[1]*7+[0,0]
def strip_tg(w):
    w=list(w); nt=ng=0
    while True:
        if len(w)>=5 and w[-5:]==TT: w=w[:-5]; nt+=1; continue
        if len(w)>=11 and w[-11:]==GG: w=w[:-11]; ng+=1; continue
        return w,nt,ng
def rl(w):
    s=''.join(map(str,w)).lstrip('0')
    return ' '.join(f"{k}{len(list(g))}" for k,g in itertools.groupby(s))
def sorbit(w,maxv=200):
    out=[]
    for v in range(maxv):
        w,nt,ng=strip_tg(w)
        out.append((rl(w),nt,ng))
        r=dv(w,edge=True)
        if r[0]!='V': out.append(r); break
        w=r[1]
    return out
if __name__=='__main__':
    import sys
    w=[int(c) for c in sys.argv[1]]
    for i,x in enumerate(sorbit(w,int(sys.argv[2]))): print(i,x)
