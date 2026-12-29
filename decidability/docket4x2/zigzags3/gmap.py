"""Clean-state round map on gap sequences. A clean state is given by gaps from the barrier
(each gap g = '0'*g + '1') then a tail of zeros before the slot; R = 0 1."""
from t22 import *
from gaps import gaps, rle
import sys
def word(gs, tailz):
    w=[]
    for g in gs: w+= [0]*g+[1]
    w+=[0]*tailz
    return w
def clean_states(gs, tailz, maxc=100000, pre='', limit=50):
    X=word(gs,tailz)
    L=list(reversed(X))+[1,1]; R=[0,1]
    out=[]
    def cb(c,L,R):
        if trim(R)==[0,1]:
            b=split(L); w,h=absw(L,R,b)
            g,z=gaps(w[:h])
            out.append((c,g,z))
    r=run_phase(L,R,maxc=maxc,cb=cb)
    return out,r
if __name__=='__main__':
    gs=eval(sys.argv[1]); tz=int(sys.argv[2])
    out,r=clean_states(gs,tz)
    for c,g,z in out[:int(sys.argv[3]) if len(sys.argv)>3 else 40]: print('%4d %s | %d'%(c,rle(g),z))
    print(r)
