import subprocess, sys
N=int(sys.argv[1]); depth=int(sys.argv[2])
seen={}
level=['-']
for d in range(depth):
    nxt=set()
    for P in level:
        out=subprocess.run(['./pbfs',P,str(N),'300000'],capture_output=True,text=True).stdout.split()
        tr=out.count('TRUNC')
        ps=set(x for x in out if x!='TRUNC')
        print('depth',d,'P=',P,'->',len(ps),'prefixes','trunc',tr, flush=True)
        for q in ps:
            if q not in seen: seen[q]=d; nxt.add(q)
    level=sorted(nxt, key=len)
    print('level',d+1,len(level), level[:20], flush=True)
    if not level: break
