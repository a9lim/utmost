import sys
T={(0,0):None,(0,1):(1,-1,1),(1,0):(1,1,2),(1,1):(0,-1,1),(2,0):(0,1,1),(2,1):(0,-1,3),(3,0):(1,-1,0),(3,1):(0,-1,3)}
S='ABCD'
def run(q,w,c0):
    tape=list(w)+[0]*50; pos=0; log=[]; cur=None
    while True:
        if pos>=len(tape)-2: tape+=[0]*50
        a=T[(q,tape[pos])]
        if a is None: log.append('HALT'); return log
        w_,d,q2=a; tape[pos]=w_
        npos=pos+(1 if d==-1 else -1)
        ext=len(tape)
        while ext and tape[ext-1]==0: ext-=1
        if npos==c0 and pos==c0-1: cur=(S[q2],''.join(map(str,tape[c0:ext]))[::-1])
        if npos==c0-1 and pos==c0: log.append('%s on %s -> %s %s'%(cur[0],cur[1],S[q2],''.join(map(str,tape[c0:ext]))[::-1]))
        if npos<0: return log
        pos=npos; q=q2
s=sys.argv[1]; c0=int(sys.argv[2])
w=[int(ch) for ch in s[::-1]]
for l in run(3,w,c0): print(l)
