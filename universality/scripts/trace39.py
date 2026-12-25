import sys
SPEC = "8LA8LA7RA4RA3LA4RA2LB1LC0RA_2LB0RB0RB5LC5LB4RB7RB8LB7RB_6LC1RC---8RA5LC3RC1RA1LC5LB"
NAMES = ["_","1","i","b","d","p","c","k","e"]  # 1<,1,1>,b,b<,b>,c,c<,c>   (_=1< blank, i=1>, d=b<, p=b>, k=c<, e=c>)
T={}
for q,row in enumerate(SPEC.split("_")):
    for s in range(9):
        e=row[3*s:3*s+3]
        T[(q,s)]=None if e=="---" else (int(e[0]),e[1],ord(e[2])-65)
I,B,C=1,3,6
def N(prods,i):
    n=1
    for j in range(i): n+=2*len(prods[j])+2
    return n
def enc(prods,w):
    k=len(prods)
    tape=[2,3]  # P_{n+1} = 1> b
    for p in reversed(prods):
        t=[3,1,3]
        for x in reversed(p): t+=[3,3]+[1]*N(prods,x)
        tape+=t
    tape+=[3]
    pos=len(tape)
    for y in w: tape+=[6]+[1]*N(prods,y)
    tape+=[8]
    return tape,pos
prods=[[1,0],[0]]; w=[0,1,0]
tape,pos=enc(prods,w)
tape=[0]*3+tape+[0]*30; pos+=3
q=2; lastd=None; steps=0
def show(tag):
    s="".join(NAMES[x] for x in tape).rstrip("_")
    print(f"{steps:6d} {'ABC'[q]} {tag} "+s[:pos]+"["+ (s[pos] if pos<len(s) else "_")+"]"+s[pos+1:])
show("start")
limit=int(sys.argv[1]) if len(sys.argv)>1 else 4000
while steps<limit:
    a=T[(q,tape[pos])]
    if a is None: show("HALT"); break
    w_,d,q2=a
    turn = (d!=lastd) or (q2!=q)
    if turn: show(f"{NAMES[tape[pos]]}->{NAMES[w_]}{d}{'ABC'[q2]}")
    tape[pos]=w_; pos+= 1 if d=="R" else -1; q=q2; lastd=d; steps+=1
