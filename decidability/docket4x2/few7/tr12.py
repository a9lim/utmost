import sys
TR={(0,0):(0,-1,1),(1,0):(1,-1,2),(1,1):(0,1,3),(2,0):(1,-1,1),(2,1):(0,-1,0),(3,0):(1,-1,2),(3,1):(1,1,1)}
S='ABCD'
def show(w,maxt=5000,W=40):
    n=len(w); OFF=60
    tape=[0]*(OFF+n+40); base=OFF+n
    for i,c in enumerate(w): tape[base-1-i]=c
    p=base;q=1;prevd=None
    for t in range(maxt):
        x=tape[p]; a=TR.get((q,x))
        d=a[1] if a else 0
        if prevd is None or d!=prevd or a is None:
            row=''.join(('#' if tape[i] else '.')+(S[q] if i==p else ' ') for i in range(base-W,base+8))
            print(f'{t:5d} {p-base:4d} {row}')
        if a is None: print('HALT');return
        tape[p]=a[0];p+=a[1];q=a[2];prevd=d
        if p>base+6: print('right');return
show([int(c) for c in sys.argv[1]], int(sys.argv[2]) if len(sys.argv)>2 else 3000)
