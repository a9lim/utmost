# Which machines satisfy the lowest-cell lemma (each pass erases a 1 at its extreme cell and leaves
# the far side untouched)? left version: every state entered by a left move has (s,0) moving left or
# halting, and (s,1), if it moves right, writes 0. right version: the mirror.
import sys
def parse(m):
    tm={}
    for q,p in enumerate(m.split('_')):
        for x in range(2):
            t=p[3*x:3*x+3]
            tm[q,x]=None if t[0]=='-' else (int(t[0]), 'R' if t[1]=='R' else 'L', ord(t[2])-65)
    return tm
def ok(tm, side):
    other='R' if side=='L' else 'L'
    ent={a[2] for a in tm.values() if a and a[1]==side}
    for s in ent:
        a0=tm[s,0]
        if a0 and a0[1]==other: return False
        a1=tm[s,1]
        if a1 and a1[1]==other and a1[0]!=0: return False
    return True
for m in sys.argv[1:]:
    tm=parse(m); print(m, 'left' if ok(tm,'L') else '-', 'right' if ok(tm,'R') else '-')
