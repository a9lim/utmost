import random,sys
from region import run
from gen import rgaps,tape_of
def gl(cells):
    ones=[i for i,c in enumerate(cells) if c]
    return [ones[i+1]-ones[i]-1 for i in range(len(ones)-1)]
def visit_words(gs, PAD=2000):
    left=tape_of(gs); out,r=run(left,PAD=PAD)
    words=[]
    orig=bytearray(PAD)+bytearray(left)
    cur=bytearray(orig)
    for (t,p,lo,reg) in out:
        cur=bytearray(cur[:lo])+bytearray(reg)
        cells=list(reversed(cur))
        while cells and cells[-1]==0: cells.pop()
        words.append(gl(cells))
    return words,r
if __name__=='__main__':
    random.seed(int(sys.argv[1])); N=int(sys.argv[2]); L=int(sys.argv[3])
    shown=0
    for trial in range(N):
        gs=rgaps(random.randint(L,L))
        w,r=visit_words(gs)
        if len(w)>=2 and w[1][:2]!=[1,2]:
            print(r, ' -> '.join(str(x) for x in w))
            shown+=1
            if shown>40: break
