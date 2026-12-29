import random
TR={(0,0):(0,-1,1),(1,0):(1,-1,2),(1,1):(0,1,3),(2,0):(1,-1,1),(2,1):(0,-1,0),(3,0):(1,-1,2),(3,1):(1,1,1)}
random.seed(11); bad=0; ex=0; dR=0; words=set()
for trial in range(20000):
    w=[1,0]+[random.randint(0,1) for _ in range(random.randint(0,24))]
    n=len(w); OFF=80; tape=bytearray(OFF+n+80); base=OFF+n
    for i,c in enumerate(w): tape[base-1-i]=c
    p=base;q=1
    R=base-1
    for t in range(20000):
        x=tape[p]
        if t>0 and q==1 and x==0 and tape[p-1]==1 and tape[p-2]==0 and not any(tape[p+1:]):
            ex+=1; words.add(tuple(tape[p-1:p-5:-1]))
            if tape[p-3]!=1 or tape[p-4]!=0: bad+=1
        if q==3 and p==R and t>0: dR+=1
        a=TR.get((q,x))
        if a is None: break
        tape[p]=a[0];p+=a[1];q=a[2]
        if p<3 or p>len(tape)-3: break
        nR=max(i for i in range(len(tape)) if tape[i]) if any(tape) else -1
        if q==3 and tape[p]==0 and p-1>nR: nR=p-1
        if nR<R: bad+=1; break
        R=nR
print('exempt hits',ex,'bad',bad,'D-enters-R',dR,'nearest cells seen',sorted(words))
