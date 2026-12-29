#!/usr/bin/env python3
"""fv.py SPEC SIDE CONFIG [STEPS]: configurations at frontier visits (SIDE L: head on 0, left blank; R: right blank)."""
import os, sys
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import tm
spec, side, cfg = sys.argv[1], sys.argv[2], sys.argv[3]
cap = int(sys.argv[4]) if len(sys.argv)>4 else 5000
T = tm.parse(spec)
c = tm.parse_cfg(cfg)
last = None; n=0
for t,q,tape,pos,d in tm.steps(T,c,cap):
    if q is None: print('%6d halt'%t); break
    nz=[k for k,v in tape.items() if v]
    s = tape.get(pos,0)
    if s==0 and ((side=='L' and (not nz or pos<min(nz))) or (side=='R' and (not nz or pos>max(nz)))):
        n+=1
        lo=min(nz+[pos]); hi=max(nz+[pos])
        print('%6d %3d %s  [%d,%d]'%(t,n,tm.fmt(q,tape,pos),lo,hi))
