import os as _os, sys as _sys
_sys.path.insert(0, _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', 'gliders3'))
import sys
from t20stk import step as step20
from t19stk import turn as step19
from streak1 import streak_of
def events(machine,L,R,limit=10**6):
    step = step20 if machine=='t20' else step19
    wall = 4 if machine=='t20' else 3
    isE = (lambda R: R==[] or R==[0]) if machine=='t20' else (lambda R: R==[])
    ev=[]; n=0
    while n<limit:
        if isE(R): ev.append((list(L),list(R)))
        if R==[] and L[:2]==[1,wall]: return ev
        r=step(L,R)
        if r[0]!='T': return ev
        L,R=r[1],r[2]; n+=1
    return ev
def readdepth(machine,L,R):
    # deepest index read as k during the excursion from (L,R) to the next E event
    step = step20 if machine=='t20' else step19
    isE = (lambda R: R==[] or R==[0]) if machine=='t20' else (lambda R: R==[])
    # tag entries with original index by using huge offsets? simpler: run with sentinel at each cut
    for cut in range(1,len(L)+1):
        P=L[:cut]
        r=streak_of(machine,P,R)
        if r[0] not in ('first','notexact'):
            return cut, r
    return None
if __name__=='__main__':
  machine=sys.argv[1]
  L0=eval(sys.argv[2]); R0=eval(sys.argv[3])
  ev=events(machine,L0,R0)
  best=None
  for i,(L,R) in enumerate(ev):
      res=readdepth(machine,L,R)
      if res is None: continue
      cut,r=res
      print(i, 'cut',cut,'streak',r[0],r[1])
