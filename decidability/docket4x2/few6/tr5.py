import sys
def trace(r, maxv=3):
    t=[]; w=[0]+[int(c) for c in r]; st='R'; s=None; v=0
    def show(tag):
        raw=''.join({'S':'101','M':'1'}[x] for x in t)
        print(f"{tag:8s} {''.join(t):24s}|{('B' if st=='R' else s)}| {''.join(map(str,w))}")
    while True:
        if st=='R':
            x=(w+[0,0,0,0])[:4]
            if all(c==0 for c in w): show('closedR');return
            if x[1:]==[0,0,0]: show('stride'); t.append('S'); w=w[3:] or [0]; continue
            if x[1:]==[0,0,1]: show('merge'); t.append('M'); w=[0,0,0]+w[4:]; continue
            if x[1:3]==[0,1]: show('halt'); return
            if x[1:3]==[1,0]: show('turnA'); st='L'; s='A'; w=[0,0,1]+w[3:]; continue
            show('turnB'); st='L'; s='B'; w=[0,0,0]+w[3:]; continue
        if not t:
            if s=='B':
                show('VISIT'); v+=1
                if v>maxv: return
                st='R'; w=[0]+w; continue
            show('closedA'); return
        tok=t[-1]
        if s=='A' and tok=='S': show('stop'); t[-1]='M'; w=[0,0]+w; st='R'; continue
        t.pop()
        if tok=='S': w=[0,1,0]+w
        else: w=[0]+w; s='A' if s=='B' else 'B'
trace(sys.argv[1], int(sys.argv[2]) if len(sys.argv)>2 else 3)
