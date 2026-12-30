# lazy-stack search: from (?·T, B, w0) find frames Y1 (popped from the unknown region, top first)
# leading to a growth without popping deeper. Returns list of (Y1 top-first, T' at growth).
import sys
sys.setrecursionlimit(100000)
def lazy(T, w0='1101', D=20, maxsteps=10**6, want='grow'):
    res=[]; stats={'cut':0,'deep':0,'fuel':0}
    # state: S (list, known part above unknown), mode, q, x/w, Y1 (list top-first)
    stack=[(list(T),'W','B',w0,[])]
    while stack:
        S,mode,q,w,Y1=stack.pop()
        steps=0
        while True:
            steps+=1
            if steps>maxsteps: stats['fuel']+=1; break
            if mode=='P':
                x=w
                if x=='' : stats['cut']+=1; break
                if x=='1101': stats['cut']+=1; break
                if x[0]=='0': S.append('a'); w=x[1:]; continue
                if x[:2]=='11': S.append('b'); w=x[2:]; continue
                if x=='1':
                    res.append((''.join(Y1),''.join(S))); break
                mode='W'; q='B'; w='1101'+x[2:]; continue
            else:
                if not S:
                    if len(Y1)>=D: stats['deep']+=1; break
                    # branch on unknown frame
                    for f in 'ab':
                        stack.append(([f],mode,q,w,Y1+[f]))
                    break
                f=S.pop()
                if f=='a':
                    if q=='A': q='B'; w='0'+w
                    elif q=='B': q='C'; w='1'+w
                    else: q='B'; w='1'+w
                else:
                    if q=='A': q='B'; w='11'+w
                    elif q=='B': q='A'; w='01'+w
                    else: S.append('a'); mode='P'; w=w[1:]
    return res,stats
if __name__=='__main__':
    T=sys.argv[1]; D=int(sys.argv[2])
    res,st=lazy(T,D=D)
    print(st, len(res))
    res.sort(key=lambda r:len(r[0]))
    for y,t in res[:20]: print(len(y), 'Y1(top first)=',y,'T\'=',t)
