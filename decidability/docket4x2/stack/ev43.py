# #43 evaluator (Example.lean `step`), with an unbounded root R of pending A jumps.
# cmds: list, top at the END. items: 'A','S','F','D', '0','1' (cons), 'R' (root, bottom).
import sys
def odd(y):
    k=0
    while k<len(y) and y[k]=='0': k+=1
    return k%2==1 if k<len(y) or True else False
def oddw(y):  # Example.odd: 0::x => !odd x ; _ => false
    k=0
    while k<len(y) and y[k]=='0': k+=1
    return k%2==1
def step(c, w):
    """one evaluator step; w is a list with front at index 0 (we use deque-like slicing for clarity).
    returns (c,w) or None if stuck"""
    top=c[-1]
    if top in '01':
        c.pop(); w.insert(0,top); return True
    if top=='R':
        if not w: return None
        c.append('A'); return True
    if top=='A':
        if w[:1]==['1']: c.pop(); w.pop(0); c.extend(['S','F']); return True
        if w[:2]==['0','0']: c.pop(); del w[:2]; c.extend(['S','A']); return True
        return None
    if top=='S':
        c.pop()
        if w[:1]==['0'] and not oddw(w[1:]): # 0y with y even -> odd count: sEnd
            w.pop(0); c.extend(['1','1','D']); return True
        c.extend(['0','A']); return True
    if top=='D':
        if w[:1]==['1']: c.pop(); w[0]='0'; return True
        if w[:2]==['0','0']: c.pop(); del w[:2]; c.extend(['1','D']); return True
        return None
    if top=='F':
        if w[:1]==['1']: c.pop(); w[0:1]=['1','0']; return True
        if w[:1]==['0']: c.pop(); w.pop(0); c.extend(['0','F']); return True
        return None
def absorb(word, trace=False):
    """feed the word letter by letter; after each original letter is absorbed print the stack"""
    c=['R']; w=list(word); n=len(w); steps=0; out=[]
    jumps=0
    while True:
        target=len(w)-1
        while len(w)>target:
            if c[-1]=='R' and w: jumps+=1
            r=step(c,w); steps+=1
            if r is None: return out, 'stuck', jumps, steps
        out.append(''.join(reversed(c)))
        if not w: return out,'end',jumps,steps
if __name__=='__main__':
    word=sys.argv[1]
    out,e,j,s=absorb(word)
    for i,st in enumerate(out): print(i+1, len(st), st)
    print(e,'R-unfoldings',j,'steps',s)
