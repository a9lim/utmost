import os
# #1: visit chains in absolute cells (visit at cell p: word printed from cell p+1). few6.
import sys,random
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','narrow'))
import fmap
M='---0LB_1RC1LC_0RD0LD_1LA1RD'
tm=fmap.parse(M); pat=fmap.Pat('B:[0]011.*')
closed=[fmap.Pat(l.strip()) for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'c1.txt')) if l.strip()]
def chain(w,steps=200000):
    tape={1:0,2:1,3:1}
    for i,c in enumerate(w): tape[4+i]=int(c)
    o,v,t,last=fmap.run(tm,[pat],1,tape,0,steps,10**6,closed)
    return o,v,t
if __name__=='__main__':
    ws=sys.argv[1:]
    for w in ws:
        o,v,t=chain(w)
        L=3+len(w)
        print(o,t,len(v))
        print('   %6s %s' % (0,' '*8+'011'+w))
        for i,(tt,q,s) in enumerate(v):
            k=i+1
            print('   %6d %s' % (tt,' '*(8-k)+s))
