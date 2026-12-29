from words import *
def seq2word(sq):
    w=[]
    for i,a in enumerate(sq):
        w+= [1,0]*a+[1]
    return w
def word2seq(w):
    # w starts with 1, no 00 in its finite part; returns segments
    w=list(w)
    while w and w[-1]==0: w.pop()
    assert w and w[0]==1
    sq=[]; i=0
    while i<len(w):
        a=0
        while i+2<len(w)+1 and w[i:i+2]==[1,0]: 
            if i+2<len(w) and w[i+2]==1: a+=1; i+=2
            else: break
        assert w[i]==1, (w,i)
        sq.append(a); i+=1
        if i<len(w): assert w[i]==1
    return sq
def Eseq(sq):
    g=E(seq2word(sq))
    if g is None: return None
    assert g[0]==0
    return word2seq(g[1:])
if __name__=='__main__':
    import itertools
    for m in range(1,4):
        for sq in itertools.product(range(4),repeat=m):
            r=Eseq(list(sq))
            print(list(sq),'->',r)
