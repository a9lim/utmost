import sys
SPEC = "3LA3LA4RA0RA2LA0RD_1LB0RB4LC4LB3RB2RB_5RA1RC3RD---2RC1RA_5LB0RD5LB---3RD2RD"
NAMES = ["_","1","b","d","p","c"]  # 0,1,b,b<(d),b>(p),c
T={}
for q,row in enumerate(SPEC.split("_")):
    for s in range(6):
        e=row[3*s:3*s+3]
        T[(q,s)]=None if e=="---" else (int(e[0]),e[1],ord(e[2])-65)
prods=[[1,1,0],[1,1]]; w=[0,1,0]
n=len(prods)
N=[1]
for p in prods: N.append(N[-1]+2*len(p))
tape=[3,2]
for i in reversed(range(n)):
    p=prods[i]
    tape+=[2,1,2]
    for a in reversed(p[2:]): tape+=[1]*N[a]+[2,2]
    tape+=[1]*N[n-1]+[2,2]+[1]*(N[n-1]-N[i])
tape+=[2]
pos=len(tape)
for i,y in enumerate(w):
    if i>0: tape+=[5]
    tape+=[1]*N[y]
tape=[0]*3+tape+[0]*400; pos+=3
q=0; lastd=None; steps=0
def show(tag):
    s="".join(NAMES[x] for x in tape).rstrip("_")
    s=s+"_"*(pos+1-len(s))
    print(f"{steps:6d} {'ABCD'[q]} {tag:8s} "+s[:pos]+"["+s[pos]+"]"+s[pos+1:])
show("start")
limit=int(sys.argv[1]) if len(sys.argv)>1 else 4000
while steps<limit:
    a=T[(q,tape[pos])]
    if a is None: show("HALT"); break
    w_,d,q2=a
    if (d!=lastd) or (q2!=q): show(f"{NAMES[tape[pos]]}->{NAMES[w_]}{d}{'ABCD'[q2]}")
    tape[pos]=w_; pos+= 1 if d=="R" else -1; q=q2; lastd=d; steps+=1
