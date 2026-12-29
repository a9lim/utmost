import sys
def parse(spec):
    rows=spec.split('_'); n=len(rows[0])//3
    tab=[]
    for r in rows:
        row=[]
        for i in range(n):
            t=r[3*i:3*i+3]
            if t[2] in 'ZH-' or t=='---': row.append(None)
            else: row.append((int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65))
        tab.append(row)
    return tab
def show(tape,pos,q,lo,hi):
    s=''
    for i in range(lo,hi+1):
        c=str(tape.get(i,0))
        s+=('['+"ABCDEFGH"[q]+c+']') if i==pos else c
    return s
def run(spec,init,pos=0,q=0,steps=200,every=1,lo=None,hi=None,quiet=False):
    tab=parse(spec); tape={i:v for i,v in enumerate(init) if v}
    for t in range(steps):
        s=tape.get(pos,0)
        if not quiet and t%every==0:
            L=lo if lo is not None else min(list(tape)+[pos])-1; H=hi if hi is not None else max(list(tape)+[pos])+1
            print(t, show(tape,pos,q,L,H))
        a=tab[q][s]
        if a is None: print('HALT',t,"ABCDEFGH"[q]+str(s)); return t
        w,d,q2=a
        if w: tape[pos]=w
        else: tape.pop(pos,None)
        pos+=d; q=q2
    return None
if __name__=='__main__':
    spec=sys.argv[1]; n=int(sys.argv[2]); st=int(sys.argv[3]) if len(sys.argv)>3 else 200
    run(spec,[1]*n,steps=st)
