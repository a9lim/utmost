# #1: chains through canonical classes in absolute cells. few6.
import sys,random
from cls1 import nxt,cls
def chain(word, maxv=50):
    # word from cell 1, B at cell 0
    base=0; out=[]
    w=word
    for k in range(maxv):
        o=nxt(w)
        if o[0]!='visit': out.append((o[0],)); break
        s,mx,t,p=o[1],o[2],o[3],o[4]
        base+=p
        c=cls(s[3:])
        out.append((c, base, s))
        w=s
    return out
if __name__=='__main__':
    random.seed(int(sys.argv[1])); n=int(sys.argv[2])
    for _ in range(int(sys.argv[3])):
        P=random.choice(['1010101','01101010','01101101'])
        t=''.join(random.choice('01') for _ in range(n))+'1'
        ch=chain('011'+P+t)
        print(P, t, len(ch)-1)
        for x in ch:
            if len(x)==1: print('   ',x[0])
            else: print('   %-9s %4d %s' % (x[0],x[1],' '*(x[1]+10)+x[2]))
