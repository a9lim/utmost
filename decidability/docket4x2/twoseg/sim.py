import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'ind'))
from vis import mach, wordsR
S='ABCDEFGH'
def visit(M, q, u, steps=200000):
    """(r, word, maxpos) | ('H',..) | ('E',..)| ('?',..); maxpos = deepest cell index read"""
    T2, m, lent, lf = M
    tape = list(u) + [0]*8
    ext = len(u)
    while ext and tape[ext-1]==0: ext-=1
    pos=0; mx=0
    for _ in range(steps):
        if pos >= ext and lf[q]: return ('E', None, mx)
        if pos >= len(tape)-1: tape += [0]*64
        if pos>mx: mx=pos
        a = T2[q*2+tape[pos]]
        if a is None: return ('H', None, mx)
        w,d,q2 = a
        tape[pos]=w
        if w and pos>=ext: ext=pos+1
        elif not w and pos==ext-1:
            while ext and tape[ext-1]==0: ext-=1
        pos += d; q=q2
        if pos<0: return (q, tuple(tape[:ext]), mx)
    return ('?', None, mx)
def s(w): return ''.join(map(str,w)) if w is not None else '-'
