import sys, random, collections
from h1lib import tapeQ, until_lv, Qof, bl
def parse(Q):
    """sweep parse from s0 (Q starts with '00' for a first-of-pair LV, start behaves as s0).
       tokens a=01, c=0011, b=111; terminals: H000, H10 (halt), T0010, T110 (turn)"""
    i=0; toks=[]
    while True:
        r=Q[i:]+'0'*6
        if r.startswith('01'): toks.append('a'); i+=2
        elif r.startswith('0011'): toks.append('c'); i+=4
        elif r.startswith('111'): toks.append('b'); i+=3
        elif r.startswith('000'): return toks,'H000',i
        elif r.startswith('10'): return toks,'H10',i
        elif r.startswith('0010'): return toks,'T0010',i
        elif r.startswith('110'): return toks,'T110',i
        else: raise Exception(r)
if __name__=='__main__':
    random.seed(1); stat=collections.Counter(); bad=0
    for t in range(int(sys.argv[1])):
        Q='00'+''.join(random.choice('01') for _ in range(random.randint(2,30)))
        if Q[-1]!='1': continue
        toks,term,i=parse(Q)
        T=tapeQ(Q); T,p2,n=until_lv(T,0)
        if p2 is None:
            stat['halt '+term]+=1; continue
        stat['pass '+term]+=1
        Q2=Qof(T,p2); toks2,term2,i2=parse(Q2)
        k=len(toks)
        if toks2[:k]!=toks:
            bad+=1
            if bad<10: print('tokens changed',Q,toks,term,'->',Q2,toks2,term2)
    print(stat,'bad',bad)
