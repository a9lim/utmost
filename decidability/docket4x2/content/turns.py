import sys, random
from sim import parse, S
def cfgparse(cfg):
    st,rest=cfg.split(':'); l,r=rest.split('['); h,r=r.split(']')
    tape={}
    for i,c in enumerate(reversed(l)): tape[-1-i]=int(c)
    tape[0]=int(h)
    for i,c in enumerate(r): tape[1+i]=int(c)
    return S.index(st),tape
def show(tape,pos,q,lo,hi):
    return ''.join(('[%s%d]'%(S[q],tape.get(i,0)) if i==pos else '%d'%tape.get(i,0)) for i in range(lo,hi+1))
def run(T,q,tape,steps,lo=-30,hi=30,mode='turn'):
    pos=0; last=0
    for t in range(steps):
        x=tape.get(pos,0); a=T[(q,x)]
        if a is None: print('%6d HALT %s'%(t,show(tape,pos,q,lo,hi))); return
        w,d,q2=a
        if mode=='all' or (d!=last):
            print('%6d %4d %s'%(t,pos,show(tape,pos,q,lo,hi)))
        last=d
        tape[pos]=w; pos+=d; q=q2
        if pos>hi+5 or pos<lo-5: print('%6d out %d'%(t,pos)); return
if __name__=='__main__':
    T=parse(sys.argv[1]); q,tape=cfgparse(sys.argv[2])
    lo,hi=int(sys.argv[4]),int(sys.argv[5])
    run(T,q,tape,int(sys.argv[3]),lo,hi,sys.argv[6] if len(sys.argv)>6 else 'turn')
