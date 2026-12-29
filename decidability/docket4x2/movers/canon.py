import sys, itertools
def cells(spec):
    out=[]
    for row in spec.split('_'):
        for s in range(2):
            t=row[3*s:3*s+3]
            out.append(None if t[0]=='-' or t[2]=='Z' else (int(t[0]), t[1], ord(t[2])-65))
    return out
def code(c,m=4):
    if c is None: return 0
    w,d,nx=c
    return 1+(2*w+(d=='R'))*m+nx
def fmt(cs):
    rows=[]
    for q in range(4):
        r=''
        for s in range(2):
            c=cs[2*q+s]
            r+='---' if c is None else '%d%s%s'%(c[0],c[1],'ABCD'[c[2]])
        rows.append(r)
    return '_'.join(rows)
def orbit(spec):
    cs=cells(spec); out=[]
    for perm in itertools.permutations(range(4)):
        # perm[old]=new
        for mir in (False,True):
            new=[None]*8
            for q in range(4):
                for s in range(2):
                    c=cs[2*q+s]
                    if c is not None:
                        w,d,nx=c
                        if mir: d='L' if d=='R' else 'R'
                        c=(w,d,perm[nx])
                    new[2*perm[q]+s]=c
            out.append(new)
    return out
def canon(spec):
    return fmt(min(orbit(spec),key=lambda cs:[code(c) for c in cs]))
for s in sys.argv[1:]:
    print(s, canon(s), 'CANONICAL' if canon(s)==s else 'not canonical')
