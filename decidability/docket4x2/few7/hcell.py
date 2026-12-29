# for each consecutive visit pair: highest changed cell (abs), lowest changed cell above new frontier region, reach
import random, sys
from fsim import W, PRE
def runfull(word, maxsteps=10**6, OFF=200):
    cells=PRE+list(word); n=len(cells)
    tape=bytearray(OFF+n+OFF)
    for i,c in enumerate(cells): tape[OFF+i]=c
    q=2;p=OFF;lo=OFF;reach=OFF
    snaps=[(0,bytes(tape),OFF)]
    for t in range(maxsteps):
        x=tape[p]
        if t>0 and q==2 and x==0 and p<=lo and tape[p+1:p+7]==bytes([0,0,0,1,0,0]):
            snaps.append((reach-OFF,bytes(tape),p)); reach=p
        a=W.get((q,x))
        if a is None: return snaps,'halt'
        tape[p]=a[0]; p+=a[1]; q=a[2]
        if p>reach: reach=p
        if p<lo: lo=p
        if p<5: return snaps,'left'
        if p>=OFF+n+2: return snaps,'esc'
    return snaps,'run'
if __name__=='__main__':
    random.seed(int(sys.argv[1])); n=int(sys.argv[2]); T=int(sys.argv[3])
    OFF=200
    from collections import Counter
    stat=Counter()
    for trial in range(T):
        w=[random.randint(0,1) for _ in range(n)]
        s,r=runfull(w)
        for k in range(1,len(s)):
            a=s[k-1][1]; b=s[k][1]
            diff=[i for i in range(len(a)) if a[i]!=b[i]]
            h=max(diff)-OFF
            stat[(k, h - (s[k-1][2]-OFF))]+=1
    for key in sorted(stat): print(key, stat[key])
