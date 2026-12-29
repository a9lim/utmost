"""rl2.py MACHINE STATE SIDE CLOSED RUNS... : one visit step per run list (4x2-growing.md §4).
RUNS is the word as runs from the head side, e.g. 0z.1b.02.11 for 0^z 1^b 0^2 1 read away from the
head; CLOSED is vmap.py's list (e.g. AL,BL,CL: those states on a blank past that end are closed).
Prints the next visit's word in the same form, or H (halt), C (closed), T (no visit)."""
import os, sys, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vmap import parse, nxt
import vmap
M=sys.argv[1]; q=ord(sys.argv[2])-65; side=sys.argv[3]
vmap.CLOSED_G.update({ord(t[0])-65:t[1] for t in sys.argv[4].split(',')})
T=parse(M)
def rle(w):
    s=w[::-1] if side=='R' else w
    return ' '.join('%s%d'%(k,len(list(g))) for k,g in itertools.groupby(s))
def fromrl(runs):
    # runs from head side: list of (sym,len); build tape-order word
    s=''.join(str(a)*b for a,b in runs)
    return s[::-1] if side=='R' else s
for spec in sys.argv[5:]:
    runs=[(int(t[0]),int(t[1:])) for t in spec.split('.')]
    w=fromrl(runs)
    r,n=nxt(T,q,side,w)
    print('%-26s -> %s (%d)'%(rle(w), rle(r) if r not in ('H','C','T') else r, n))
