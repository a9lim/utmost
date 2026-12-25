import sys,re
sys.path.insert(0,'scratch')
from margin import *
def rl(c):
    for u in ("01","10","001","011","100","110","010","101","0001","0111","0011","1110","1101","1011","1000","0100","0010"):
        c=re.sub("((?:%s){3,})"%u,lambda m,u=u:" (%s)^%d "%(u,len(m.group(0))//len(u)),c)
    c=re.sub(r"(1{4,})",lambda m:" 1^%d "%len(m.group(0)),c)
    c=re.sub(r"(0{4,})",lambda m:" 0^%d "%len(m.group(0)),c)
    return re.sub(' +',' ',c).strip()
def words(spec,reflect,maxwords=120):
    T=parse(spec,reflect)
    enter=sorted(set(a[2] for a in T.values() if a and a[1]==1))
    seen={():None}; dq=deque([()]); 
    while dq:
        w=dq.popleft()
        for q in enter:
            k,q2,nw,mx=visit(T,q,w)
            if k=='back' and nw not in seen and len(seen)<maxwords:
                seen[nw]=(w,q,q2,mx); dq.append(nw)
    return seen,enter
if __name__=='__main__':
    for line in open(sys.argv[1]):
        p=line.split(); spec=p[0]
        print('##',line.strip()[:110])
        for reflect,name in ((True,'L'),(False,'R')):
            seen,enter=words(spec,reflect)
            if len(seen)<120: continue
            ws=sorted(seen,key=len)[-int(sys.argv[2]):]
            for w in ws:
                pw,q,q2,mx=seen[w]
                print('  %s in=%s out=%s: %s  <-  %s'%(name,'ABCD'[q],'ABCD'[q2],rl(''.join(map(str,w))),rl(''.join(map(str,pw)))))
