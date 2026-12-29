import sys
# H1 = ---0LB_1LC1LB_1RD0RA_1LB0RC ; A0 B1 C2 D3
T = {(0,0):None,(0,1):(0,-1,1),(1,0):(1,-1,2),(1,1):(1,-1,1),(2,0):(1,1,3),(2,1):(0,1,0),(3,0):(1,-1,1),(3,1):(0,1,2)}
def run(tape,q,pos,cap=10**6,show=None):
    tape=dict(tape); t=0
    while t<cap:
        s=tape.get(pos,0)
        ks=[i for i,v in tape.items() if v]
        lo=min(ks+[pos]); hi=max(ks+[pos])
        ev=''
        if all(tape.get(i,0)==0 for i in range(lo-1,pos)): ev+='L'
        if all(tape.get(i,0)==0 for i in range(pos+1,hi+2)): ev+='R'
        if show: show(t,tape,q,pos,ev,s)
        a=T[(q,s)]
        if a is None: return t+1,tape
        tape[pos]=a[0]; pos+=a[1]; q=a[2]; t+=1
    return None,tape
def fmt(tape,q,pos,lo,hi):
    out=''
    for i in range(lo,hi+1):
        c='1' if tape.get(i,0) else '0'
        if i==pos: c='['+c+']'
        out+=c
    return 'ABCD'[q]+':'+out
if __name__=='__main__':
    w=sys.argv[1]; q='ABCD'.index(sys.argv[2]); p=int(sys.argv[3]); mode=sys.argv[4]
    LO=int(sys.argv[5]); HI=int(sys.argv[6])
    tape={i:int(c) for i,c in enumerate(w)}
    prev=[None]
    def show(t,tape,q,pos,ev,s):
        mark=''
        if q==0 and s==1 and 'L' in ev: mark='Lex'
        if q==2 and s==0 and 'R' in ev: mark='Rex'
        if mode=='all' or mark or (mode=='B' and q==1 and prev[0]!=1):
            print('%5d %-4s %s'%(t,mark,fmt(tape,q,pos,LO,HI)))
        prev[0]=q
    r=run(tape,q,p,show=show); print('halt',r[0])
