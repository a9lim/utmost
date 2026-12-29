# check #4 zig modes on zipper configs: (q, left nearest-first, head, right)
def parse(m):
    tm={}
    for q,p in enumerate(m.split('_')):
        for x in range(2):
            t=p[3*x:3*x+3]
            tm[q,x]=None if t[0]=='-' else (int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
    return tm
tm=parse('1LB---_1LC0LA_1LB0RD_0RB1RC')
def step(c):
    q,L,h,R=c
    a=tm[q,h]
    if a is None: return None
    w,d,q2=a
    if d==1: return (q2,[w]+L,R[0] if R else 0,R[1:])
    else: return (q2,L[1:],L[0] if L else 0,[w]+R)
def runk(c,k):
    for _ in range(k): c=step(c)
    return c
S={'A':0,'B':1,'C':2,'D':3}
L=['x','y','z']  # symbolic tail markers
# P'(I): D at r holding 1, left O::I::L, right I::c::rest
for c in (0,1):
    print("P'(1) c=%d"%c, runk((3,[0,1]+L,1,[1,c,'R1','R2']),2))
    print("P'(0) c=%d"%c, runk((3,[0,1]+L,0,[1,c,'R1','R2']),8))
    print("Q(1) c=%d"%c, runk((1,[0,0,1]+L,1,[1,c,'R1','R2']),14))
    print("Q(0) c=%d"%c, runk((1,[0,0,1]+L,0,[1,c,'R1','R2']),8))
print('--- ends')
def rununtil(c, maxk=200):
    for k in range(maxk):
        q,Lf,h,R=c
        if q==2 and h==0 and all(v==0 for v in R if v in (0,1)) and not [v for v in R if v not in (0,0)] and Lf[:4]==[1,0,1,0]:
            return k,c
        c2=step(c)
        if c2 is None: return k,'halt'
        c=c2
    return None,c
print("end P'(0)", rununtil((3,[0,1]+L,0,[1])))
print("end Q(0)", rununtil((1,[0,0,1]+L,0,[1])))
