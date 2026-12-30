import sys, random
FR={'a':'0','b':'10'}
def runZ(Z, maxsteps=10**6, out=print, every=False):
    S=list(Z); mode='W'; x=None; q='B'; w='1101'; g=1
    L0=sum(len(FR[f]) for f in Z)
    def show(tag):
        if mode=='P': t=''.join(FR[f] for f in S)+'[11]'+x
        else: t=''.join(FR[f] for f in S)+'<'+q+'>'+w
        out(('%-4s g=%d '%(tag,g))+t[max(0,L0-40):])
    show('G0')
    for st in range(maxsteps):
        if mode=='P':
            if x=='' : show('rr'); return
            if x=='1101': show('gl'); return
            if x[0]=='0': S.append('a'); x=x[1:]; continue
            if x[:2]=='11': S.append('b'); x=x[2:]; continue
            if x=='1': g+=1; mode='W'; q='B'; w='1101'; show('G'); continue
            mode='W'; q='B'; w='1101'+x[2:]; show('bnc'); continue
        else:
            if not S: show('ret'); return
            f=S.pop()
            if f=='a':
                if q=='A': q='B'; w='0'+w
                elif q=='B': q='C'; w='1'+w
                else: q='B'; w='1'+w
            else:
                if q=='A': q='B'; w='11'+w
                elif q=='B': q='A'; w='01'+w
                else: S.append('a'); mode='P'; x=w[1:]; show('rel')
random.seed(int(sys.argv[1]))
Z=''.join(random.choice('ab') for _ in range(int(sys.argv[2])))
print(Z)
runZ(Z)
