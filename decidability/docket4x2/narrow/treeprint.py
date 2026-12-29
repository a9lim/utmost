"""treeprint.py MACHINE PATTERN DEPTH [CLOSED]: print every unknown read of the read tree (as tree.py), with the state, step and the other side."""
import sys
sys.path.insert(0, __import__('os').path.dirname(__file__))
import tree as T
m=sys.argv[1]; pat=sys.argv[2]; D=int(sys.argv[3])
tm=T.parse(m)
closed=[T.CPat(l.strip()) for l in open(sys.argv[4] if len(sys.argv)>4 else 'closed/%s.txt'%m) if l.strip()]
out=[]
def ex(q,L,h,R,t,path,D):
    while True:
        if t and any(c.match(q,L,h,R) for c in closed):
            out.append((path,'closed@%d %s'%(t,'ABCD'[q]))); return
        tr=tm[q,h]
        if tr is None: out.append((path,'halt@%d'%(t+1))); return
        w,d,q=tr; t+=1
        src,dst=(L,R) if d<0 else (R,L)
        dst=T.Side([w]+dst.k,dst.t)
        if src.k: h=src.k[0]; src=T.Side(src.k[1:],src.t)
        elif src.t=='B': h=0
        else:
            if len(path)>=D: out.append((path,'...')); return
            out.append((path,'read by %s@%d other=%s'%('ABCD'[q],t,''.join(map(str,dst.k)))))
            for b,(hh,tail) in (('e',(0,'B')),('0',(0,'U')),('1',(1,'U'))):
                s2=T.Side([],tail)
                if d<0: ex(q,s2,hh,dst,t,path+b,D)
                else: ex(q,dst,hh,s2,t,path+b,D)
            return
        if d<0: L,R=src,dst
        else: L,R=dst,src
for q,L,h,R in T.start(pat):
    ex(q,L,h,R,0,'',D)
for p,s in out: print('%-10s %s'%(p or '-',s))
