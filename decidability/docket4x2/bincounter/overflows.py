#!/usr/bin/env python3
"""overflows.py L: frontier visits from D:L[0] in parsed form; marks overflows (digit count/W change)."""
import sys
from lexcheck import frontier_tapes
from parse import parse
def tapestr(ones, head):
    lo=min(ones) if ones else head
    return ''.join('1' if i in ones else '0' for i in range(lo, head))
if __name__=='__main__':
    L=sys.argv[1]
    o,r=frontier_tapes(L)
    prev=None
    for (t,ones,head,mn) in o:
        s=tapestr(ones,head); p=parse(s)
        if p is None: print(t,'unparsed',s); prev=None; continue
        W,g0,d,g,tail=p
        key=(W,g0,len(d))
        flag='' if prev==key else '  <== '
        if tail=='11110' or flag: print(t, 'W=%s g0=%d digs=%s gaps=%s tail=%s'%(W,g0,''.join(map(str,d)),g,tail), flag, 'min=%d'%(mn-min(ones)))
        prev=key
    print(r)
