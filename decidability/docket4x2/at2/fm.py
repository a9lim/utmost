"""AT2 frontier map on words (tape order). x-alone semantics: blanks left of word.
dv(w) -> ('V', w') next D frontier visit, ('H',), ('C',) closed (A walks off left / head reaches blank left)."""
import sys, itertools, random
T={(0,0):(1,-1,0),(0,1):(0,-1,1),(1,0):(1,-1,2),(1,1):(0,1,3),(2,0):(0,-1,0),(2,1):None,(3,0):(0,1,1),(3,1):(1,1,3)}
def dv(w, cap=10**7, edge=False):
    """D on blank right of w. edge=True: report 'E',state when head first reaches cell -1 (left of w)."""
    tape=bytearray(w)+bytearray(4); pos=len(w); q=3; n=0; hi=len(w)
    first=True
    while n<cap:
        if pos<0:
            if edge: return ('E',q,n)
            # x-alone: A on blank with all blank left = closed; B/C on blank left
            if q==0: return ('C',n)
            # B at -1 reads 0 -> 1LC; C at -2 reads 0 -> 0LA -> A at -3: closed
            return ('C',n)
        if pos>=len(tape): tape+=bytearray(len(tape))
        s=tape[pos]
        if q==3 and s==0 and pos>=hi and not first:
            # frontier: all blank right?
            if not any(tape[pos:]):
                return ('V',list(tape[:pos]),n)
        first=False
        a=T[q,s]
        if a is None: return ('H',n)
        wv,d,nq=a
        tape[pos]=wv
        if wv and pos>=hi: hi=pos+1
        pos+=d; q=nq; n+=1
    return ('CAP',n)
def strip0(w):
    i=0
    while i<len(w) and w[i]==0: i+=1
    return w[i:]
