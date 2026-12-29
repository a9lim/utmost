import re
PATS=[l.strip() for l in open(__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'..','few8','c12.txt')) if l.strip()]
CP=[]
for P in PATS:
    q,rest=P.split(':')
    L,rest=rest.split('[')
    h,R=rest.split(']')
    CP.append((q,re.compile(L),h,re.compile(R)))
def inclosed(tape,p,q,lo,hi):
    # tape dict; lo..hi covers all nonblank
    h=str(tape.get(p,0))
    lw=''.join(str(tape.get(i,0)) for i in range(min(lo,p),p))
    rw=''.join(str(tape.get(i,0)) for i in range(p+1,max(hi,p)+1))
    lw=lw.lstrip('0'); rw=rw.rstrip('0')
    for (cq,L,ch,R) in CP:
        if cq!=q or ch!=h: continue
        okL=any(L.fullmatch('0'*k+lw) for k in range(10))
        if not okL: continue
        if any(R.fullmatch(rw+'0'*k) for k in range(10)): return True
    return False
