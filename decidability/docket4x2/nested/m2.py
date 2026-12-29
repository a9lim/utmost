# M2 = ---1LB_0RC1RD_1RB0LC_1LA0LD, right side: tail near-first, deeper = +1 (R)
import sys, itertools, collections
S='ABCD'
T={(0,0):None,(0,1):(1,-1,1),(1,0):(0,1,2),(1,1):(1,1,3),(2,0):(1,1,1),(2,1):(0,-1,2),(3,0):(1,-1,0),(3,1):(0,-1,3)}
def visit(q,w,fuel=10**7):
    tape=list(w)+[0]*64; pos=0; maxpos=0; steps=0
    while steps<fuel:
        steps+=1
        if pos>=len(tape)-2: tape+=[0]*64
        a=T[(q,tape[pos])]
        if a is None: return 'H',None,maxpos,steps
        wr,d,q2=a; tape[pos]=wr; pos+=d; q=q2
        if pos>maxpos: maxpos=pos
        if pos<0:
            while tape and tape[-1]==0: tape.pop()
            return S[q],tuple(tape),maxpos,steps
    return 'F',None,maxpos,steps
def s(w): return ''.join(map(str,w)) if w is not None else '-'
if __name__=='__main__':
    for n in range(0,6):
        for w in itertools.product((0,1),repeat=n):
            row=[]
            for q in (1,2):
                r,o,mp,st=visit(q,w)
                row.append('%s(%s)=%s:%s'%(S[q],s(w),r,s(o)))
            print('   '.join(row))
