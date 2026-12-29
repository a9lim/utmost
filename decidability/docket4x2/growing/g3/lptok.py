"""The left pass of a #34 visit at token level.

At the right pass's turn (the first D on 0), the cells from the left end to the turn are tokens
1^j 0 (the right pass's output). Record, for each token boundary b (a token's trailing 0, right
to left), the state in which the head first arrives there after the turn and the cells right of
b at that moment (as runs of 1s). Returns (tokens, arrivals, outcome)."""
import sys, random, collections
from vis import parse, runs, word, M34, M28
def lp(w, m=M34, fuel=10**6):
    T=parse(m)
    N=len(w)+300; off=100
    tape=bytearray(N+off)
    for i,c in enumerate(w): tape[off+1+i]=int(c)
    pos=off; q=1; n=0; turned=False; bounds=[]; arr=[]; k=None
    def rside(p):
        hi=max(i for i in range(len(tape)) if tape[i]) if any(tape) else p
        return ''.join(str(b) for b in tape[p+1:hi+1])
    while n<fuel:
        s=tape[pos]
        if n>0 and q==1 and s==0 and not any(tape[:pos]):
            return toks, arr, ('V', ''.join(str(b) for b in tape[pos+1:]).rstrip('0'))
        if not turned and q==3 and s==0 and n>3:
            turned=True
            lft=''.join(str(b) for b in tape[:pos]).lstrip('0')
            start=pos-len(lft)
            # tokens: lft = (1^j 0)* then the B' 1 (the odd run's last 1)
            assert lft.endswith('1'), lft
            body=lft[:-1]
            toks=[len(r) for r in body.split('0')[:-1]] if body else []
            bounds=[start+i for i,c in enumerate(lft) if c=='0']
            k=len(bounds)-1   # next boundary to arrive at (rightmost first)
            arr.append(('turn','D',rside(pos)))
        a=T[q,s]
        if a is None: return (toks if turned else None), arr, ('H',)
        wr,d,nq=a; tape[pos]=wr; pos+=d; q=nq; n+=1
        if turned and k is not None and k>=0 and pos==bounds[k]:
            arr.append((k,'ABCD'[q],rside(pos))); k-=1
        if pos>len(tape)-50: return (toks if turned else None), arr, ('C',)
    return toks, arr, ('F',)
def R(x,lim=6):
    rs=runs(x.rstrip('0')) if x.rstrip('0') else []
    return rs[:lim]+(['...'] if len(rs)>lim else [])
if __name__=='__main__':
    w=word(eval(sys.argv[1]))
    toks,arr,out=lp(w)
    print('tokens',toks)
    for k,st,rs in arr:
        j = toks[k] if isinstance(k,int) and k < len(toks) else None
        print(' ',k,st,'next token j=%s'%j, R(rs,10))
    print(out[0], runs(out[1]) if out[0]=='V' else '')
