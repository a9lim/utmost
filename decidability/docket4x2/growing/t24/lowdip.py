# §7.1: the stretch after a d = 0 visit can go below t - 5 (here to t - 9) and still settle.
# python3 lowdip.py   (k = 3 blocks, the R of the example)
from walk7 import *
U='00010';k=3
R='010100000010101111100000001110001010100011'
S=fromword(U*k+R); x=0
while True:
    r=step(S,x); x=r
    if isvis(S,x): break
kk,R2=visword(S,x)
print('d = 0 visit at',x,'k',kk,"R'",R2)
t=x+5*kk; mn=None; passed=False; x2=x
while True:
    r=step(S,x2)
    if isinstance(r,str): break
    x2=r
    if x2>=t: passed=True
    if passed and (mn is None or x2<mn): mn=x2
    if isvis(S,x2): r='V'; break
print('next stretch ends',r,'lowest cell after reaching t: t',mn-t)
